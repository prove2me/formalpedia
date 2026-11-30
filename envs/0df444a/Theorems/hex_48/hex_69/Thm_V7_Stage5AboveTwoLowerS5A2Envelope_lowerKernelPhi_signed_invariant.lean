-- Prove2me | Theorems.hex_48.hex_69.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_signed_invariant
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_signed_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:01:09.252876+00:00
-- url     : https://prove2.me/theorems/48694373-566d-4fa3-a74c-6c314cf931e2
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lower Kernel Phi signed invariant
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the lower Kernel Phi signed invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L8-L15
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L8-L15

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lowerKernelPhi_signed_invariant {p r theta : ℝ} (hp : 2 < p)
    (hr : r ≠ 0) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x : Point d) :
    lowerKernelPhi r theta (Q x) = lowerKernelPhi r theta x := by sorry
