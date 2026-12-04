-- Prove2me | Theorems.hex_2c.hex_38.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_get_set_thread_local
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_get_set_thread_local
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T02:19:14.206432+00:00
-- url     : https://prove2.me/theorems/2c382515-c6dd-5ce7-8bc0-2197fdd4df87
-- title:
--   internal.h, CRYPTO_get_thread_local and CRYPTO_set_thread_local — the calling thread's slot, set once
-- statement:
--   Total correctness of `bssl::CRYPTO_get_thread_local` and `bssl::CRYPTO_set_thread_local` (symbols `getTlSym`, `setTlSym`), not exported, under `internalOkAll` with `getTlSpec` and `setTlSpec` (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched (`set` may also end the process for lack of memory).
--
--   Both are stated over `tlState env e`, the thread-local layer with the calling thread's error slot holding $e$: `g_destructors` (slot 0 `NULL` or `err_state_free`, the other 32 bytes zero), `g_destructors_lock` (40 zero bytes or an unlocked mutex), and one of three phases: before the once routine has run (`g_thread_local_init_once`, `g_thread_local_key_created` and `g_thread_local_key` zero, $e$ = `NULL`); after it failed to create the key (the once object done, `g_thread_local_key_created` $= 0$, $e$ = `NULL`; only when the C library is not reliable, `env.reliable` false); after it created the key $k$ (`g_thread_local_key_created` $= 1$, $k$ in `g_thread_local_key`, its value $v$ for the calling thread `NULL` with $e$ = `NULL`, or a 40-byte `malloc` block whose first 8 bytes are $e$ and the other 32 zero).
--
--   `CRYPTO_get_thread_local(index)` (frame 4,128 bytes), ghost $e$:
--   - **Before:** `w0` $= 0$ (`OPENSSL_THREAD_LOCAL_ERR`); `tlState env e`.
--   - **After:** `x0` $= e$; `tlState env e` (the phase may have advanced, the slot still $e$).
--
--   `CRYPTO_set_thread_local(index, value, destructor)` (frame 4,192 bytes), ghost $s$:
--   - **Before:** `w0` $= 0$, `x1` $= s$, `x2` the address of `err_state_free`; `tlState env 0` (the slot `NULL`); `errState env.A s []` ($s$ a 400-byte `malloc` block holding an error state with the empty queue); the allocator's pool and `errno`.
--   - **After:** either `w0` $= 1$ with `tlState env s` and the error state at $s$ kept, or, only when the C library is not reliable, `w0` $= 0$ with `tlState env 0` and $s$ no longer owned (freed through the destructor); the pool and `errno` (some value) in both.
--
--   The contracts cover the calls `err_get_state` makes: the index `OPENSSL_THREAD_LOCAL_ERR` only, and for `set` the destructor `err_state_free`, a fresh error state, and a slot still `NULL`, which is the header's “only be called once per thread for a given `index`”.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (CRYPTO_get_thread_local, CRYPTO_set_thread_local)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_get_set_thread_local :
    internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")) := by
  sorry
