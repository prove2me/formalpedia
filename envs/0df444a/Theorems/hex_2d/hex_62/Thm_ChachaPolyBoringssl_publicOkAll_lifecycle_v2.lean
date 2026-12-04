-- Prove2me | Theorems.hex_2d.hex_62.Thm_ChachaPolyBoringssl_publicOkAll_lifecycle_v2
-- name    : ChachaPolyBoringssl.publicOkAll_lifecycle_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:27:25.953912+00:00
-- url     : https://prove2.me/theorems/2d62bc6f-7219-54a9-bb49-2f21adbb9292
-- title:
--   aead.h, the context's life cycle — zero, init, init_with_direction, cleanup, new and free
-- statement:
--   For each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, six exports meet their contracts under `publicOkAll` with the library-state representation `repC` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched (`new` may also end the process for lack of memory, and `init` and `init_with_direction` when they fail on a thread that has no error state yet). The error state $q$ is `none` while the calling thread has none and `some` of its queue once it exists (`ErrQ`). A context is 576 bytes: the 8-byte `aead` pointer, `state` (the key in `state[0..32)`, bytes 8–39), the `tag_len` byte at offset 568. `ctxAfterInit k key tl c` is $c$ with the `aead` pointer $k$'s table, the key at bytes 8–39 and the byte $tl$ at 568, every other byte kept; `ctxCleared c` is $c$ with the `aead` pointer `NULL`, every other byte kept; `effTagLen` maps a requested tag length 0 to 16.
--   - `EVP_AEAD_CTX_zero(ctx)` (`ctxZeroSpec`, frame 4,096 bytes): from 576 owned bytes at `ctx`, 576 zero bytes there.
--   - `EVP_AEAD_CTX_init(ctx, aead, key, key_len, tag_len, impl)` and `EVP_AEAD_CTX_init_with_direction(ctx, aead, key, key_len, tag_len, dir)` (`ctxInitSpec`, frame 4,304 bytes each), ghost $(c, kb, ro, q)$: **Before:** 576 owned bytes $c$ at `ctx`; `x1` $=$ $k$'s table; `x3` $= |kb|$ key bytes $kb$ at `x2` (owned or read-only); `libState repC env q`; `x5` unconstrained. **After:** when `initErr` names no error, `w0` $= 1$, `ctxAfterInit k kb (effTagLen tag_len) c` at `ctx`, the error state still $q$. **Fails** (`initErr`, in this order): `key_len` $\ne 32$: `CIPHER_R_UNSUPPORTED_KEY_SIZE`; `tag_len` $> 16$: `CIPHER_R_TOO_LARGE`; then `w0` $= 0$, `ctxCleared c` at `ctx`, the error pushed (`libPushed repC env q`); or, when $q$ is `none`, the process ends for lack of memory. The key bytes are handed back in every case.
--   - `EVP_AEAD_CTX_cleanup(ctx)` (`ctxCleanupSpec`, frame 32 bytes), ghost $c$: from 576 owned bytes $c$ at `ctx` whose `aead` pointer is `NULL` or one of the two tables (`AeadPtrOk`), `ctxCleared c`.
--   - `EVP_AEAD_CTX_new(aead, key, key_len, tag_len)` (`ctxNewSpec`, frame 4,352 bytes), ghost $(kb, ro, q)$: **Before:** `x0` $=$ $k$'s table; `x2` $= |kb|$ key bytes at `x1` (owned or read-only); `libState repC env q`. **After:** `x0` $= p$; if $p \ne$ `NULL`, `initErr` names no error, $p$ is an `OPENSSL_malloc` block of 576 bytes (`opensslBlock`) holding `ctxAfterInit k kb (effTagLen tag_len) (zeros 576)`, and the error state is still $q$. **Fails:** $p$ = `NULL` with the error `initErr` names pushed (`Pushed env.reliable q`), or, only when the C library is not reliable (`env.reliable` false), with `ERR_R_MALLOC_FAILURE` pushed (the allocation failed). The process may also end for lack of memory.
--   - `EVP_AEAD_CTX_free(ctx)` (`ctxFreeSpec`, frame 4,128 bytes), ghost $p$: **Before:** `x0` $= p$; the allocator's pool; when $p \ne$ `NULL`, an `OPENSSL_malloc` block of 576 bytes at $p$ whose `aead` pointer is `NULL` or one of the two tables. **After:** the pool alone, the block given back.
--
--   `EVP_AEAD_CTX_cleanup` leaves the key in the context, as the C code does (the two AEADs allocate nothing). The header says `EVP_AEAD_CTX_free` frees through `OPENSSL_free`, which zeroes the memory; the contract does not state the zeroing, since the freed bytes are no longer owned. `EVP_AEAD_CTX_free` touches no error queue, and the `impl` and `dir` arguments are ignored.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_zero, EVP_AEAD_CTX_init, EVP_AEAD_CTX_init_with_direction, EVP_AEAD_CTX_cleanup, EVP_AEAD_CTX_new, EVP_AEAD_CTX_free)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOkAll_lifecycle_v2 :
    ∀ k : Kind,
      publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAll "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free")) := by
  sorry
