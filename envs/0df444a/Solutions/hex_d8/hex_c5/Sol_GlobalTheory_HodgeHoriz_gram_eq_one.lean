-- Prove2me | solution 1 for GlobalTheory.HodgeHoriz.gram_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:21.160717+00:00
-- url     : https://prove2.me/submissions/2e68ff8f-59ec-45eb-a2da-8ab9260c5965

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz
namespace GlobalTheory.HodgeHoriz
theorem _root_.solution {n : ℕ} {H e : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ k l, form H (fun a => e a k) (fun a => e a l) = if k = l then 1 else 0) :
    eᵀ * H * eᴴᵀ = 1 := by
  ext k l
  rw [one_apply, ← h k l, form_eq_sum]
  simp only [mul_apply, Finset.sum_mul, transpose_apply, conjTranspose_apply, star_def]
  rw [Finset.sum_comm]
end GlobalTheory.HodgeHoriz
