-- Prove2me | Theorems.hex_30.hex_c5.Thm_XClr_B_regsR_xclr
-- name    : XClr.B.regsR_xclr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T16:53:11.892138+00:00
-- url     : https://prove2.me/theorems/30c5d782-0ce1-5d95-a536-db8b6ab5e244
-- title:
--   XClr.B.regsR_xclr: intermediate lemma of Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyClear.xchacha_seal_clears_key_false`, carved for this platform from the Lean development *Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `XClr.B`, with `open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl`, `open Conc XQ789 XQ791`):
--
--   ```lean
--   theorem regsR_xclr (b : Bool) :
--       (List.range 32).map (fun i => (Rg (kk b)).read (BitVec.ofNat 5 i)) = RL
--   ```
--
--   **Definitions.** The statement is written with `XClr.kk`, `XClr.B.RL` and `XClr.B.Rg` (definitions bundle `XClr000` of this split).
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

theorem regsR_xclr (b : Bool) :
    (List.range 32).map (fun i => (Rg (kk b)).read (BitVec.ofNat 5 i)) = RL := by
  sorry

end XClr.B
end
