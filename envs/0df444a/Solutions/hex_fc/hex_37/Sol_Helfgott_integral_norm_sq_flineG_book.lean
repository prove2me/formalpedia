-- Prove2me | solution 1 for Helfgott.integral_norm_sq_flineG_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:04:17.43603+00:00
-- url     : https://prove2.me/submissions/c9373838-aebb-491b-83ed-3d0e9c8affd2

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
import Theorems.hex_1a.hex_ab.Thm_Helfgott_integral_norm_sq_fourier_book
import Theorems.hex_41.hex_fb.Thm_Helfgott_integral_norm_sq_PhiG_book
import Theorems.hex_2e.hex_a2.Thm_Helfgott_integrable_exp_neg_abs_book
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap
open Helfgott

/-- Continuous functions with `‖g x‖ ≤ C e^{−c|x|}` are in `L¹ ∩ L²`. -/
theorem integrable_memLp_of_exp {g : ℝ → ℂ} (hg : Continuous g) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖g x‖ ≤ C * Real.exp (-(c * |x|))) : Integrable g ∧ MemLp g 2 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg (g 0)).trans (hb 0); simp at this; exact this
  refine ⟨((integrable_exp_neg_abs_book hc).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs_book (c := 2 * c) (by linarith)).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := hb x
  have h0 := norm_nonneg (g x)
  have : (C * Real.exp (-(c * |x|))) ^ 2 = C ^ 2 * Real.exp (-(2 * c * |x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  nlinarith [pow_le_pow_left₀ h0 h 2]

variable {φ : ℝ → ℂ} {C c : ℝ}

theorem integrable_PhiG (hp : PlancherelData φ C c) : Integrable (PhiG φ) :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).1

theorem memLp_PhiG (hp : PlancherelData φ C c) : MemLp (PhiG φ) 2 :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).2

theorem solution {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    ∫ t, ‖flineG φ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), ‖φ v‖ ^ 2 := by
  simp only [flineG]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (PhiG φ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos (by positivity), smul_eq_mul,
    integral_norm_sq_fourier_book (integrable_PhiG hp) (memLp_PhiG hp), integral_norm_sq_PhiG_book]
