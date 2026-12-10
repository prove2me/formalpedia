-- Prove2me | Theorems.hex_23.hex_46.Thm_AeadNoLeaksBoringssl_internalOkAll_thread_local_destructor
-- name    : AeadNoLeaksBoringssl.internalOkAll_thread_local_destructor
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:57:44.184136+00:00
-- url     : https://prove2.me/theorems/2346f9a1-9002-5195-b3ea-f3554469e46d
-- title:
--   thread_pthread.cc, thread_local_destructor — at thread exit frees every block the library holds for the thread
-- statement:
--   `internalOkAll ChachaPolyBoringsslV2.tldSym (exitSpec (fr "thread_local_destructor") repC)` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): for every CPU, environment and hooks with `EnvOk`, `thread_local_destructor(arg)` (frame 4,192 bytes), ghost `(o, made)`, entered with `arg` the thread-local array's address (`o.arrayAddr`, `NULL` without one), the library state `repC env o made`, the thread-specific data as the C library leaves it when it calls the destructor (`tsdExit`: the key's cells, the thread's value for the key reset to `NULL`; without the key, no block) and the allocator's pool, returns with `tsdExit` unchanged, the pool, and the trace grown by allocator events that, replayed from `o`'s blocks, leave no block: it frees the error state (through `err_state_free`, run as program code) and the array. Or, only when the threads interface is not reliable (`pthread_mutex_lock` on `g_destructors_lock` failed), it returns with the trace unchanged, freeing nothing. The rest of the library state is not given back: the thread is gone. Every other contract keeps the key's value equal to the array's address (`tsdView`, part of `libState`), so the argument and the state assumed here are those POSIX gives the destructor: the thread's non-`NULL` value, after resetting it to `NULL`.
--
--   A process's main thread ending with `exit()` runs no destructors; that case has no contract here.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (thread_local_destructor) and POSIX pthread_key_create (destructors at thread exit)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_thread_local_destructor :
    internalOkAll ChachaPolyBoringsslV2.tldSym (exitSpec (fr "thread_local_destructor") repC) := by
  sorry
