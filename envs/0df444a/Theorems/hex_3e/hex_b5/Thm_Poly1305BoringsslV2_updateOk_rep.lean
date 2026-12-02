-- Prove2me | Theorems.hex_3e.hex_b5.Thm_Poly1305BoringsslV2_updateOk_rep
-- name    : Poly1305BoringsslV2.updateOk_rep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:36:31.813024+00:00
-- url     : https://prove2.me/theorems/3eb53cdb-7e38-4cc5-8566-641a8e998b38
-- title:
--   BoringSSL Poly1305 (18d1ab4f) on AArch64 — CRYPTO_poly1305_update maintains the representation predicate Rep
-- statement:
--   `Poly1305BoringsslV2.updateOk Rep`: the exported function `CRYPTO_poly1305_update` of the AArch64 object code of BoringSSL's `poly1305.cc` at commit `18d1ab4f` (`Poly1305BoringsslV2.boringsslPoly1305Lib`) meets the contract `Poly1305Boringssl.updateSpec Poly1305BoringsslV2.Rep`, with total correctness, under every placement of the library under which it is `Placeable`. For every frame $R$ and every entry state with the stack pointer 16-byte aligned, with `x0 = state` owning 512 bytes $st$ such that `Rep state st key m`, the bytes $inp$ readable at `x1 = in`, `x2` $= |inp|$ and the 64 bytes below the stack pointer lent, separately from $R$: execution terminates and returns to the caller with the stack pointer and the callee-saved registers restored, $R$ untouched, $inp$ unchanged, the stack frame handed back and 512 bytes $st'$ at `state` with `Rep state st' key (m ++ inp)`; it never panics, exits or runs out of memory.
--
--   `Rep` is the representation predicate of the bundle `Poly1305BoringsslV2_Rep`. With `Poly1305BoringsslV2.initOk_rep` and `Poly1305BoringsslV2.finishOk_rep` this gives the mission's goal `Poly1305BoringsslV2.subroutineOk_init_update_finish`.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 198-245 (CRYPTO_poly1305_update), compiled for AArch64

import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep

namespace Poly1305BoringsslV2

theorem updateOk_rep :
    updateOk Rep := by
  sorry

end Poly1305BoringsslV2
