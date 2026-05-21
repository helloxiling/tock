// Licensed under the Apache License, Version 2.0 or the MIT License.
// SPDX-License-Identifier: Apache-2.0 OR MIT
// Copyright Tock Contributors 2022.

//! SHA
//!
//! Usage
//! -----
//!
//! ```rust,ignore
//! let sha = &earlgrey::sha::HMAC;
//!
//! let mux_sha = static_init!(MuxSha<'static, lowrisc::sha::Sha>, MuxSha::new(sha));
//! digest::DigestMut::set_client(&earlgrey::sha::HMAC, mux_sha);
//!
//! let virtual_sha_user = static_init!(
//!     VirtualMuxSha<'static, lowrisc::sha::Sha>,
//!     VirtualMuxSha::new(mux_sha)
//! );
//! let sha = static_init!(
//!     capsules::sha::ShaDriver<'static, VirtualMuxSha<'static, lowrisc::sha::Sha>>,
//!     capsules::sha::ShaDriver::new(
//!         virtual_sha_user,
//!         board_kernel.create_grant(&memory_allocation_cap),
//!     )
//! );
//! digest::DigestMut::set_client(virtual_sha_user, sha);
//! ```

use capsules_core::driver;
use core::cell::Cell;
use kernel::errorcode::into_statuscode;
use kernel::grant::{AllowRoCount, AllowRwCount, Grant, UpcallCount};
use kernel::hil::digest;
use kernel::processbuffer::{ReadableProcessBuffer, WriteableProcessBuffer};
use kernel::syscall::{CommandReturn, SyscallDriver};
use kernel::utilities::cells::{OptionalCell, TakeCell};
use kernel::utilities::leasable_buffer::SubSlice;
use kernel::utilities::leasable_buffer::SubSliceMut;
use kernel::{ErrorCode, ProcessId};

/// Syscall driver number.
pub const DRIVER_NUM: usize = driver::NUM::Sha as usize;

/// Upcalls for SHA operations completing.
mod upcall {
    pub const COMPLETE: usize = 0;
    pub const COUNT: u8 = 1;
}

/// Ids for read-only allow buffers
mod ro_allow {
    pub const DATA: usize = 0;
    pub const COMPARE: usize = 1;
    /// The number of allow buffers the kernel stores for this grant
    pub const COUNT: u8 = 2;
}

/// Ids for read-write allow buffers
mod rw_allow {
    pub const DEST: usize = 0;
    /// The number of allow buffers the kernel stores for this grant
    pub const COUNT: u8 = 1;
}

#[derive(Copy, Clone, PartialEq)]
enum UserSpaceOp {
    Run,
    Update,
    Verify,
}

#[derive(Default)]
pub struct App {
    pending_run_app: Option<ProcessId>,
    sha_operation: ShaOperation,
    op: Cell<Option<UserSpaceOp>>,
    data_offset: usize,
}

#[derive(Default)]
enum ShaOperation {
    #[default]
    Sha256,
    Sha384,
    Sha512,
}

pub struct ShaDriver<'a, H: digest::Digest<'a, DIGEST_LEN>, const DIGEST_LEN: usize> {
    sha: &'a H,

    active: Cell<bool>,

    apps: Grant<
        App,
        UpcallCount<{ upcall::COUNT }>,
        AllowRoCount<{ ro_allow::COUNT }>,
        AllowRwCount<{ rw_allow::COUNT }>,
    >,
    processid: OptionalCell<ProcessId>,

    data_buffer: TakeCell<'static, [u8]>,
    data_copied: Cell<usize>,
    dest_buffer: TakeCell<'static, [u8; DIGEST_LEN]>,
}

impl<
        'a,
        H: digest::Digest<'a, DIGEST_LEN> + digest::Sha256 + digest::Sha384 + digest::Sha512,
        const DIGEST_LEN: usize,
    > ShaDriver<'a, H, DIGEST_LEN>
{
    pub fn new(
        sha: &'a H,
        data_buffer: &'static mut [u8],
        dest_buffer: &'static mut [u8; DIGEST_LEN],
        grant: Grant<
            App,
            UpcallCount<1>,
            AllowRoCount<{ ro_allow::COUNT }>,
            AllowRwCount<{ rw_allow::COUNT }>,
        >,
    ) -> ShaDriver<'a, H, DIGEST_LEN> {
        ShaDriver {
            sha,
            active: Cell::new(false),
            apps: grant,
            processid: OptionalCell::empty(),
            data_buffer: TakeCell::new(data_buffer),
            data_copied: Cell::new(0),
            dest_buffer: TakeCell::new(dest_buffer),
        }
    }

    fn run(&self, processid: ProcessId) -> Result<(), ErrorCode> {
        // Save this process as the active process.
        self.processid.set(processid);

        self.apps
            .enter(processid, |app, kernel_data| {
                // First, set the operation of the underlying hasher.
                match app.sha_operation {
                    ShaOperation::Sha256 => self.sha.set_mode_sha256()?,
                    ShaOperation::Sha384 => self.sha.set_mode_sha384()?,
                    ShaOperation::Sha512 => self.sha.set_mode_sha512()?,
                }

                // Now, start copying data from the allowed buffer into our `data_buffer`
                // and then share that data with the underlying hasher.
                kernel_data
                    .get_readonly_processbuffer(ro_allow::DATA)
                    .and_then(|data| {
                        data.enter(|data| {
                            self.data_buffer.take().map_or(Err(ErrorCode::FAIL), |buf| {
                                // Copy as much data as we have or as much as we can fit in our
                                // kernel buffer.
                                let copy_len = core::cmp::min(data.len(), buf.len());
                                let _ =
                                    data[0..copy_len].copy_to_slice_or_err(&mut buf[0..copy_len]);

                                // Save how far into the buffer we are.
                                app.data_offset = copy_len;

                                // Add data to the hasher.
                                let mut lease_buf = SubSliceMut::new(buf);
                                lease_buf.slice(0..copy_len);
                                if let Err((e, buf)) = self.sha.add_mut_data(lease_buf) {
                                    self.data_buffer.replace(buf.take());
                                    Err(e)
                                } else {
                                    Ok(())
                                }
                            })
                        })
                    })
                    .unwrap_or(Err(ErrorCode::RESERVE))
            })
            .unwrap_or_else(|err| Err(err.into()))
    }

    fn check_queue(&self) {
        for appiter in self.apps.iter() {
            let started_command = appiter.enter(|app, _| {
                // If an app is already running let it complete
                if self.processid.is_some() {
                    return true;
                }

                // If this app has a pending command let's use it.
                app.pending_run_app.take().is_some_and(|processid| {
                    // Mark this driver as being in use.
                    self.processid.set(processid);
                    // Actually make the buzz happen.
                    self.run(processid) == Ok(())
                })
            });
            if started_command {
                break;
            }
        }
    }

    fn calculate_digest(&self) -> Result<(), ErrorCode> {
        self.data_copied.set(0);

        if let Err(e) = self
            .sha
            .run(self.dest_buffer.take().ok_or(ErrorCode::RESERVE)?)
        {
            // Error, clear the processid and data
            self.sha.clear_data();
            self.processid.clear();
            self.dest_buffer.replace(e.1);

            return Err(e.0);
        }

        Ok(())
    }

    fn verify_digest(&self) -> Result<(), ErrorCode> {
        self.data_copied.set(0);

        if let Err(e) = self
            .sha
            .verify(self.dest_buffer.take().ok_or(ErrorCode::RESERVE)?)
        {
            // Error, clear the processid and data
            self.sha.clear_data();
            self.processid.clear();
            self.dest_buffer.replace(e.1);

            return Err(e.0);
        }

        Ok(())
    }
}

impl<
        'a,
        H: digest::Digest<'a, DIGEST_LEN> + digest::Sha256 + digest::Sha384 + digest::Sha512,
        const DIGEST_LEN: usize,
    > digest::ClientData<DIGEST_LEN> for ShaDriver<'a, H, DIGEST_LEN>
{
    // Because data needs to be copied from a userspace buffer into a kernel (RAM) one,
    // we always pass mut data; this callback should never be invoked.
    fn add_data_done(&self, _result: Result<(), ErrorCode>, _data: SubSlice<'static, u8>) {}

    fn add_mut_data_done(&self, _result: Result<(), ErrorCode>, data: SubSliceMut<'static, u8>) {
        // Unconditionally return our kernel buffer.
        self.data_buffer.replace(data.take());

        // Continue with the active process. If there is more data to add, do that.
        // If all data has been added, then do the requested operation.
        self.processid.map(move |processid| {
            self.apps
                .enter(processid, move |app, kernel_data| {
                    // Check if we have more data to copy.

                    kernel_data
                        .get_readonly_processbuffer(ro_allow::DATA)
                        .and_then(|data| {
                            data.enter(|data| {
                                let remaining = data.len() - app.data_offset;

                                if remaining > 0 {
                                    // More data to add.
                                    self.data_buffer.take().map(|buf| {
                                        let copy_len = core::cmp::min(remaining, buf.len());
                                        let src_start = app.data_offset;
                                        let src_end = src_start + copy_len;

                                        let _ = data[src_start..src_end]
                                            .copy_to_slice_or_err(&mut buf[0..copy_len]);

                                        // Save how far into the buffer we are.
                                        app.data_offset = src_end;

                                        // Add data to the hasher.
                                        let mut lease_buf = SubSliceMut::new(buf);
                                        lease_buf.slice(0..copy_len);
                                        if let Err((e, buf)) = self.sha.add_mut_data(lease_buf) {
                                            self.sha.clear_data();
                                            self.processid.clear();
                                            self.data_buffer.replace(buf.take());
                                            // Notify the process.
                                            let _ = kernel_data.schedule_upcall(
                                                upcall::COMPLETE,
                                                (into_statuscode(e.into()), 0, 0),
                                            );
                                        }
                                    })
                                } else {
                                    // No more data to copy. Run the hash.
                                    self.dest_buffer.take().map(|buf| {
                                        if let Err((e, buf)) = self.sha.run(buf) {
                                            // Error, clear the processid and data
                                            self.sha.clear_data();
                                            self.processid.clear();
                                            self.dest_buffer.replace(buf);
                                            // Notify the process.
                                            let _ = kernel_data.schedule_upcall(
                                                upcall::COMPLETE,
                                                (into_statuscode(e.into()), 0, 0),
                                            );
                                        }
                                    })
                                }
                            })
                        })
                        .map_err(|e| {
                            // No longer a shared buffer. This is a problem.
                            self.sha.clear_data();
                            self.processid.clear();
                            let _ = kernel_data.schedule_upcall(
                                upcall::COMPLETE,
                                (into_statuscode(e.into()), 0, 0),
                            );
                        })
                })
                .map_err(|err| {
                    if err == kernel::process::Error::NoSuchApp
                        || err == kernel::process::Error::InactiveApp
                    {
                        self.sha.clear_data();
                        self.processid.clear();
                    }
                })
        });

        self.check_queue();
    }
}

impl<
        'a,
        H: digest::Digest<'a, DIGEST_LEN> + digest::Sha256 + digest::Sha384 + digest::Sha512,
        const DIGEST_LEN: usize,
    > digest::ClientHash<DIGEST_LEN> for ShaDriver<'a, H, DIGEST_LEN>
{
    fn hash_done(&self, result: Result<(), ErrorCode>, digest: &'static mut [u8; DIGEST_LEN]) {
        self.processid.map(|id| {
            self.apps
                .enter(id, |_, kernel_data| {
                    self.sha.clear_data();

                    let pointer = digest.as_ref()[0] as *mut u8;

                    let _ = kernel_data
                        .get_readwrite_processbuffer(rw_allow::DEST)
                        .and_then(|dest| {
                            dest.mut_enter(|dest| {
                                let len = dest.len();

                                if len < DIGEST_LEN {
                                    dest.copy_from_slice(&digest[0..len]);
                                } else {
                                    dest[0..DIGEST_LEN].copy_from_slice(digest);
                                }
                            })
                        });

                    let _ = match result {
                        Ok(()) => kernel_data.schedule_upcall(0, (0, pointer as usize, 0)),
                        Err(e) => kernel_data
                            .schedule_upcall(0, (into_statuscode(e.into()), pointer as usize, 0)),
                    };

                    // Clear the current processid as it has finished running
                    self.processid.clear();
                })
                .map_err(|err| {
                    if err == kernel::process::Error::NoSuchApp
                        || err == kernel::process::Error::InactiveApp
                    {
                        self.processid.clear();
                    }
                })
        });

        self.check_queue();
        self.dest_buffer.replace(digest);
    }
}

impl<
        'a,
        H: digest::Digest<'a, DIGEST_LEN> + digest::Sha256 + digest::Sha384 + digest::Sha512,
        const DIGEST_LEN: usize,
    > digest::ClientVerify<DIGEST_LEN> for ShaDriver<'a, H, DIGEST_LEN>
{
    fn verification_done(
        &self,
        result: Result<bool, ErrorCode>,
        compare: &'static mut [u8; DIGEST_LEN],
    ) {
        self.processid.map(|id| {
            self.apps
                .enter(id, |_app, kernel_data| {
                    self.sha.clear_data();

                    let _ = match result {
                        Ok(equal) => kernel_data.schedule_upcall(1, (0, equal as usize, 0)),
                        Err(e) => kernel_data.schedule_upcall(1, (into_statuscode(e.into()), 0, 0)),
                    };

                    // Clear the current processid as it has finished running
                    self.processid.clear();
                })
                .map_err(|err| {
                    if err == kernel::process::Error::NoSuchApp
                        || err == kernel::process::Error::InactiveApp
                    {
                        self.processid.clear();
                    }
                })
        });

        self.check_queue();
        self.dest_buffer.replace(compare);
    }
}

impl<
        'a,
        H: digest::Digest<'a, DIGEST_LEN> + digest::Sha256 + digest::Sha384 + digest::Sha512,
        const DIGEST_LEN: usize,
    > SyscallDriver for ShaDriver<'a, H, DIGEST_LEN>
{
    /// Setup and run a SHA hash.
    ///
    /// We expect userspace to setup buffers for the key, data and digest.
    /// These buffers must be allocated and specified to the kernel from the
    /// above allow calls.
    ///
    /// We expect userspace not to change the value while running. If userspace
    /// changes the value we have no guarantee of what is passed to the
    /// hardware. This isn't a security issue, it will just prove the requesting
    /// app with invalid data.
    ///
    /// The driver will take care of clearing data from the underlying implementation
    /// by calling the `clear_data()` function when the `hash_complete()` callback
    /// is called or if an error is encountered.
    ///
    /// ### `command_num`
    ///
    /// - `0`: driver check
    /// - `1`: set_algorithm
    /// - `2`: hash
    /// - `3`: verify
    fn command(
        &self,
        command_num: usize,
        data1: usize,
        _data2: usize,
        processid: ProcessId,
    ) -> CommandReturn {
        self.apps
            .enter(processid, |app, _kernel_data| {
                match command_num {
                    // set_algorithm
                    1 => {
                        match data1 {
                            // SHA256
                            0 => {
                                app.sha_operation = ShaOperation::Sha256;
                                CommandReturn::success()
                            }
                            // SHA384
                            1 => {
                                app.sha_operation = ShaOperation::Sha384;
                                CommandReturn::success()
                            }
                            // SHA512
                            2 => {
                                app.sha_operation = ShaOperation::Sha512;
                                CommandReturn::success()
                            }
                            _ => CommandReturn::failure(ErrorCode::NOSUPPORT),
                        }
                    }

                    // hash
                    2 => {
                        // There is an active app, so queue this request (if possible).
                        if app.pending_run_app.is_some() {
                            // No more room in the queue, nowhere to store this
                            // request.
                            CommandReturn::failure(ErrorCode::NOMEM)
                        } else {
                            // We can store this, so lets do it.
                            app.pending_run_app = Some(processid);
                            app.op.set(Some(UserSpaceOp::Run));
                            CommandReturn::success()
                        }
                    }

                    // update
                    3 => {
                        // There is an active app, so queue this request (if possible).
                        if app.pending_run_app.is_some() {
                            // No more room in the queue, nowhere to store this
                            // request.
                            CommandReturn::failure(ErrorCode::NOMEM)
                        } else {
                            // We can store this, so lets do it.
                            app.pending_run_app = Some(processid);
                            app.op.set(Some(UserSpaceOp::Update));
                            CommandReturn::success()
                        }
                    }

                    // // finish
                    // // Compute final hash yet, useful after a update command
                    // 4 => {
                    //     if app_match {
                    //         if let Err(e) = self.calculate_digest() {
                    //             let _ = kernel_data
                    //                 .schedule_upcall(0, (into_statuscode(e.into()), 0, 0));
                    //         }
                    //         CommandReturn::success()
                    //     } else {
                    //         // We don't queue this request, the user has to call
                    //         // `update` first.
                    //         CommandReturn::failure(ErrorCode::OFF)
                    //     }
                    // }

                    // // verify
                    // 5 => {
                    //     // There is an active app, so queue this request (if possible).
                    //     if app.pending_run_app.is_some() {
                    //         // No more room in the queue, nowhere to store this
                    //         // request.
                    //         CommandReturn::failure(ErrorCode::NOMEM)
                    //     } else {
                    //         // We can store this, so lets do it.
                    //         app.pending_run_app = Some(processid);
                    //         app.op.set(Some(UserSpaceOp::Verify));
                    //         CommandReturn::success()
                    //     }
                    // }

                    // // verify_finish
                    // // Use key and data to compute hash and compare it against
                    // // the digest, useful after a update command
                    // 6 => {
                    //     if app_match {
                    //         let _ = kernel_data
                    //             .get_readonly_processbuffer(ro_allow::COMPARE)
                    //             .and_then(|compare| {
                    //                 compare.enter(|compare| {
                    //                     let mut static_buffer_len = 0;
                    //                     self.dest_buffer.map(|buf| {
                    //                         // Determine the size of the static buffer we have
                    //                         static_buffer_len = buf.len();

                    //                         if static_buffer_len > compare.len() {
                    //                             static_buffer_len = compare.len()
                    //                         }

                    //                         self.data_copied.set(static_buffer_len);

                    //                         // Copy the data into the static buffer
                    //                         compare[..static_buffer_len]
                    //                             .copy_to_slice(&mut buf[..static_buffer_len]);
                    //                     });
                    //                 })
                    //             });

                    //         if let Err(e) = self.verify_digest() {
                    //             let _ = kernel_data
                    //                 .schedule_upcall(1, (into_statuscode(e.into()), 0, 0));
                    //         }
                    //         CommandReturn::success()
                    //     } else {
                    //         // We don't queue this request, the user has to call
                    //         // `update` first.
                    //         CommandReturn::failure(ErrorCode::OFF)
                    //     }
                    // }

                    // default
                    _ => CommandReturn::failure(ErrorCode::NOSUPPORT),
                }
            })
            .unwrap_or_else(|err| err.into())
    }

    fn allocate_grant(&self, processid: ProcessId) -> Result<(), kernel::process::Error> {
        self.apps.enter(processid, |_, _| {})
    }
}
