-- Prove2me | Theorems.hex_2f.hex_4a.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error
-- name    : ChachaPolyBoringssl.internalOkAll_ERR_put_error
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T02:26:03.205361+00:00
-- url     : https://prove2.me/theorems/2f4ac931-c992-58a3-b11f-53d5b3732e49
-- title:
--   err.h, ERR_put_error — appends an error to the thread's queue, dropping the least recent when full
-- statement:
--   Total correctness of `ERR_put_error(library, unused, reason, file, line)` (`w0`–`w2`, `x3`, `w4`) under `internalOkAll` with `putErrorSpec`, the library-state representation `repC` and a stack frame of 4,256 bytes (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the thread has no error state yet (which the call allocates), the process ends for lack of memory. Ghost: the calling thread's error state $s$ (`ErrQ`): `none` while it has none, `some q` with its queue $q$, oldest first.
--   - **Before:** not both `w0` $= 2$ (`ERR_LIB_SYS`) and `w2` $= 0$; `libState repC env s`: the thread-local layer with the thread's error slot `NULL` for `none` and, for `some q`, pointing to its 400-byte error state (sixteen 24-byte entries, `top`, `bottom`, `to_free`) holding $q$ in its ring; the allocator's pool; `errno`.
--   - **After:** `libPushed repC env s c` with $c$ = `packOf` of the entry registers, `ERR_PACK(library, reason)` $= (\texttt{w0} \ll 24) \mid (\texttt{w2} \mathbin{\&} \texttt{0xfff})$ on 32 bits, that is the error state $s'$ with `Pushed env.reliable s c s'`: for `some q`, `some (errPush q c)` ($c$ appended, keeping the 15 most recent errors, the oldest dropped); for `none`, a new state holding just $c$, or, only when the C library is not reliable (`env.reliable` false), still `none` (the error dropped because the error state could not be allocated or registered).
--
--   The contract leaves out `ERR_LIB_SYS` with reason 0, for which the C code reads `errno` as the reason; no caller in the library makes that call. `file` and `line` are stored in the entry but are not part of the queue the representation exposes. The function is declared in the public header `include/openssl/err.h` and judged with `internalOkAll`, which does not ask for an export.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/err/err.cc (ERR_put_error)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_ERR_put_error :
    internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC) := by
  sorry
