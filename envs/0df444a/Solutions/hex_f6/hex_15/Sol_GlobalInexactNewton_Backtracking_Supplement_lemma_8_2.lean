-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:46.685723+00:00
-- url     : https://prove2.me/submissions/33058e05-3e9a-4361-b780-3a04a83f7bb7

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F) (x s : E)
    (η : ℝ) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hFx : ‖F x‖ ≠ 0)
    (hstep : InexactNewtonCond F x s η) :
    (1 - η) / (1 + η) ≤ residualAngle F x s := by
      obtain ⟨h0, h1⟩ := hη
      unfold InexactNewtonCond at hstep
      unfold residualAngle
      generalize fderiv ℝ F x s = b at hstep ⊢
      generalize F x = a at hstep hFx ⊢
      have hA : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFx)
      have hBu : ‖b‖ ≤ (1 + η) * ‖a‖ := by
        have h := norm_sub_le (a + b) a
        rw [add_sub_cancel_left] at h
        linarith
      have hBl : (1 - η) * ‖a‖ ≤ ‖b‖ := by
        have h := norm_sub_le (a + b) b
        rw [add_sub_cancel_right] at h
        linarith
      have hB : 0 < ‖b‖ := lt_of_lt_of_le (mul_pos (by linarith) hA) hBl
      have hin : (1 - η) * ‖a‖ ^ 2 ≤ |inner ℝ a b| := by
        have e : (inner ℝ a (a + b) : ℝ) = ‖a‖ ^ 2 + inner ℝ a b := by
          rw [inner_add_right, real_inner_self_eq_norm_sq]
        have c : (inner ℝ a (a + b) : ℝ) ≤ ‖a‖ * ‖a + b‖ := real_inner_le_norm _ _
        have d : ‖a‖ * ‖a + b‖ ≤ ‖a‖ * (η * ‖a‖) :=
          mul_le_mul_of_nonneg_left hstep hA.le
        have f := neg_le_abs (inner ℝ a b : ℝ)
        nlinarith
      rw [div_le_div_iff₀ (by linarith) (mul_pos hA hB)]
      have k1 : (1 - η) * (‖a‖ * ‖b‖) ≤ (1 - η) * (‖a‖ * ((1 + η) * ‖a‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBu hA.le) (by linarith)
      have k2 : (1 - η) * ‖a‖ ^ 2 * (1 + η) ≤ |inner ℝ a b| * (1 + η) :=
        mul_le_mul_of_nonneg_right hin (by linarith)
      nlinarith
