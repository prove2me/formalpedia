-- Prove2me | Theorems.hex_03.hex_84.Thm_AeadNoLeaksBoringssl_goalOk_noLeaks
-- name    : AeadNoLeaksBoringssl.goalOk_noLeaks
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-08T22:59:10.807198+00:00
-- url     : https://prove2.me/theorems/03842230-551a-5c90-9ca0-d68bf223b1aa
-- title:
--   BoringSSL's ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 — every function a user can call, and thread exit, account exactly for the heap blocks they allocate and free
-- statement:
--   `GoalOk` (bundle `AeadNoLeaksBoringssl_Spec`): `NonVacuous` (some CPU, environment with a reliable threads interface, and hooks satisfy `EnvOk` and `LibcWorks`), and there is one representation `Rep : LibRep` of the library state (an environment, the blocks the library holds for the calling thread, `TlBlocks`: none, the 40-byte thread-local array, or the array and the 400-byte error state, and whether the key was created, to a separation-logic assertion; every contract adds `tsdView`, the key's cells and the thread's value for it, the array's address) such that:
--   - `InitOk Rep`: the all-zero load image of the writable data objects, with the C library's capacity for one more key, is `Rep env .none false` next to `tsdView env .none false` (a program starts with the library holding no block and no key);
--   - `CommonOk Rep`: `ERR_get_error`, `ERR_clear_error` (exports), `ERR_put_error`, `OPENSSL_malloc`, `OPENSSL_free` (declared in the installed headers `err.h` and `mem.h`; symbols of the block, not exports of the linked block) meet their contracts at any address, and `thread_local_destructor` meets `exitSpec`: called at thread exit with the array, the key's value already reset to `NULL` as POSIX does, it frees every block the library holds for the thread, or (only with a threads interface that is not reliable) none;
--   - `ApiOk .chacha Rep` and `ApiOk .xchacha Rep`: for each AEAD, its getter, the four length queries, `EVP_AEAD_CTX_zero`, `_new`, `_free`, `_init`, `_init_with_direction`, `_cleanup`, `_aead`, `_get_iv`, `_tag_len` at any address, and `_seal`, `_open`, `_seal_scatter`, `_open_gather`, `_sealv`, `_openv`, `_openv_detached` with the bytes their preconditions own or read below $2^{48}$, meet their contracts.
--
--   Every contract states the call's effect on the heap through the trace: on a normal return the trace has grown by allocator events only, each allocation at an address not live, which replayed from the blocks the library held and the blocks the caller handed in (a context to `EVP_AEAD_CTX_free`, a block to `OPENSSL_free`) leave exactly the blocks the library holds after and the blocks handed to the caller (a context from `EVP_AEAD_CTX_new`, a block from `OPENSSL_malloc`). The library's blocks only grow, by at most the array and the error state. Functions that cannot allocate leave the trace unchanged. Ending the process for lack of memory is admitted only when the allocator has no room for the requests the call makes (`NoRoom`). Since the judgments quantify over environments with a reliable threads interface and without, each contract holds in both, and the paths only a failing `pthread_*` call reaches (an error state freed after a failed `set`, the destructor's lock failing and freeing nothing) are admitted only without one.
--
--   `aead.h`: “EVP_AEAD_CTX_new allocates an `EVP_AEAD_CTX`, calls `EVP_AEAD_CTX_init` and returns the `EVP_AEAD_CTX`, or NULL on error.”; “EVP_AEAD_CTX_free calls `EVP_AEAD_CTX_cleanup` and `OPENSSL_free` on `ctx`.” `crypto/internal.h`: “The destructor function will be called when a thread exits to free this thread-local data.”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, err.h, mem.h (every function a user can call) and thread exit

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.goalOk_noLeaks :
    GoalOk := by
  sorry
