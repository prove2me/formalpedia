-- Prove2me | solution 1 for GlobalTheory.HodgeHoriz.sum_form_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:37.516736+00:00
-- url     : https://prove2.me/submissions/ddb634fc-a312-4921-bb5d-c8f88ddca967

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Theorems.hex_d8.hex_c5.Thm_GlobalTheory_HodgeHoriz_gram_eq_one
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
    (h : ∀ k l, form H (fun a => e a k) (fun a => e a l) = if k = l then 1 else 0)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, form H (M *ᵥ fun a => e a i) (fun a => e a i) = M.trace := by
  have h1 : H * eᴴᵀ * eᵀ = 1 := by
    have := gram_eq_one h
    rw [Matrix.mul_assoc] at this
    exact mul_eq_one_comm.1 this
  have h2 : ∀ i, form H (M *ᵥ fun a => e a i) (fun a => e a i) = ((M * e)ᵀ * H * eᴴᵀ) i i := by
    intro i
    rw [form_eq_sum]
    simp only [mul_apply, Finset.sum_mul, transpose_apply, conjTranspose_apply, star_def, mulVec,
      dotProduct]
    rw [Finset.sum_comm]
  simp only [h2]
  change ((M * e)ᵀ * H * eᴴᵀ).trace = _
  rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    h1, Matrix.mul_one, trace_transpose]
end GlobalTheory.HodgeHoriz
