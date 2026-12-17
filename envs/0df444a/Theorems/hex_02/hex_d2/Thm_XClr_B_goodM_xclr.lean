-- Prove2me | Theorems.hex_02.hex_d2.Thm_XClr_B_goodM_xclr
-- name    : XClr.B.goodM_xclr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T16:48:18.686679+00:00
-- url     : https://prove2.me/theorems/02d27073-94f6-5aff-aaa4-0bef1f4f2a9c
-- title:
--   XClr.B.goodM_xclr: intermediate lemma of Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyClear.xchacha_seal_clears_key_false`, carved for this platform from the Lean development *Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `XClr.B`, with `open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl`, `open Conc XQ789 XQ791`):
--
--   ```lean
--   theorem goodM_xclr (b : Bool) : goodR (st (kk b)) 78 (st (kk b)) = true
--   ```
--
--   **Definitions.** The statement is written with `XClr.kk`, `XClr.B.goodR` and `XClr.Conc.st` (definitions bundle `XClr000` of this split).
--
--   **Used by.** The proof of `ChachaPolyClear.xchacha_seal_clears_key_false` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model), Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc XQ789 XQ791

theorem goodM_xclr (b : Bool) : goodR (st (kk b)) 78 (st (kk b)) = true := by
  sorry

end XClr.B
end
