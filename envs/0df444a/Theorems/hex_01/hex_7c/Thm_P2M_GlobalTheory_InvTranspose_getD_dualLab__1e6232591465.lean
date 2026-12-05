-- Prove2me | Theorems.hex_01.hex_7c.Thm_P2M_GlobalTheory_InvTranspose_getD_dualLab__1e6232591465
-- name    : P2M_GlobalTheory_InvTranspose_getD_dualLab__1e6232591465
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:45.913499+00:00
-- url     : https://prove2.me/theorems/017c8396-a4a5-5a7a-b0a9-4d65734e8a8f
-- title:
--   P2 M Global Theory Inv Transpose get D dual Lab  1e6232591465: P2 M Global Theory Inv Transpose get D dual Lab  1e6232591465
-- statement:
--   The P2 M Global Theory Inv Transpose get D dual Lab  1e6232591465 construction uses the P2 M Global Theory Inv Transpose get D dual Lab  1e6232591465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L80-L87

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {L : Type} [Field L] {n : ℕ}

theorem P2M_GlobalTheory_InvTranspose_getD_dualLab__1e6232591465 (d : List ℤ) (hd : d.length = n) (i : Fin n) :
    (dualLab d).getD i.1 0 = -(d.getD i.rev.1 0) := by sorry

alias «GlobalTheory».«InvTranspose».«getD_dualLab'» := P2M_GlobalTheory_InvTranspose_getD_dualLab__1e6232591465
