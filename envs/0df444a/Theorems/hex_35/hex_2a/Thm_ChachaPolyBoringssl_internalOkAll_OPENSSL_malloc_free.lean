-- Prove2me | Theorems.hex_35.hex_2a.Thm_ChachaPolyBoringssl_internalOkAll_OPENSSL_malloc_free
-- name    : ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T02:31:21.539711+00:00
-- url     : https://prove2.me/theorems/352abbb3-6b5e-5a5d-aaa4-6434126deeb9
-- title:
--   mem.h, OPENSSL_malloc and OPENSSL_free — allocation with a length prefix, zeroed when freed
-- statement:
--   Total correctness of `OPENSSL_malloc(size)` and `OPENSSL_free(ptr)` (`x0`) under `internalOkAll` with `opensslMallocSpec` (with the library-state representation `repC`) and `opensslFreeSpec` (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched (`OPENSSL_malloc` may also end the process for lack of memory). An `OPENSSL_malloc` block of $n$ bytes at $p$ (`opensslBlock`) is the `malloc` block of $n + 8$ bytes at $p - 8$ (its token, $p \ne 8$, $p - 8$ 16-aligned, in user space), whose first 8 bytes hold $n$ little-endian.
--
--   `OPENSSL_malloc(size)` (frame 4,288 bytes), ghost the error state $s$ (`ErrQ`: `none`, or `some q` with the queue $q$), $n$ = `size`:
--   - **Before:** `libState repC env s` (the library state with error state $s$, the allocator's pool, `errno`).
--   - **After:** `x0` $= p$. If $p \ne$ `NULL`: an `OPENSSL_malloc` block of $n$ bytes at $p$ and $n$ owned bytes of unspecified content at $p$, the error state still $s$.
--   - **Fails:** $p$ = `NULL` with `ERR_R_MALLOC_FAILURE` (`ERR_LIB_CRYPTO`) pushed (`libPushed repC env s`), which with a reliable C library (`env.reliable` true) happens only when $n + 8 \ge 2^{64}$.
--
--   `OPENSSL_free(ptr)` (frame 4,128 bytes), ghost $(p, n)$:
--   - **Before:** `x0` $= p$; the allocator's pool; when $p \ne$ `NULL`, an `OPENSSL_malloc` block of $n$ bytes at $p$ and its $n$ bytes.
--   - **After:** the allocator's pool alone: the block and its bytes are given back.
--
--   The header says `OPENSSL_free` zeroes the memory before freeing it; the contract does not state the zeroing, since the freed bytes are no longer owned after the call. The weak `OPENSSL_memory_alloc` and `OPENSSL_memory_free` are undefined (`EnvOk`), so the contract is the length-prefix path of `mem.cc`.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (OPENSSL_malloc, OPENSSL_free)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free :
    internalOkAll "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC) ∧
      internalOkAll "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free")) := by
  sorry
