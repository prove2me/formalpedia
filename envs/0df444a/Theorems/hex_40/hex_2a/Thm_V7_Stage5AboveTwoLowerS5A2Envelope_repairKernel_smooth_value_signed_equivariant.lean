-- Prove2me | Theorems.hex_40.hex_2a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_smooth_value_signed_equivariant
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_smooth_value_signed_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:07:00.552456+00:00
-- url     : https://prove2.me/theorems/402a1317-b20d-5b4c-87a3-d576934221cf
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel smooth value signed equivariant
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the repair Kernel smooth value signed equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L78-L89
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L78-L89

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_smooth_value_signed_equivariant {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ)
      (Q Qdual : Point d → Point d),
      O3.IsConvexObjective ell → IsOneLipschitz p ell →
      SignedLpSymmetry p Q Qdual → ∀ x,
      ((repairKernel p d).smooth chi (fun z ↦ ell (Q z))).value x =
        ((repairKernel p d).smooth chi ell).value (Q x) := by sorry
