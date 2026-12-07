-- Prove2me | solution 1 for Helfgott.integrable_expSum_sq_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:34:35.038554+00:00
-- url     : https://prove2.me/submissions/916b0f32-9638-4066-8f12-308d8d81553b

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Integrable (fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2) AddCircle.haarAddCircle := by
  have hfourier : ∀ (n : ℤ) (x : AddCircle (1 : ℝ)), ‖fourier n x‖ = 1 := by
    intro n x
    rw [fourier_apply, Circle.norm_coe]
  have hcont : Continuous fun α : AddCircle (1 : ℝ) => expSum a α := by
    refine continuous_tsum (fun n => ?_) ha (fun n x => ?_)
    · exact continuous_const.mul (map_continuous (fourier (n : ℤ)))
    · rw [norm_mul, hfourier, mul_one]
  have hbound : ∀ α : AddCircle (1 : ℝ), ‖expSum a α‖ ≤ ∑' n, ‖a n‖ := by
    intro α
    have hs : Summable fun n : ℕ => ‖a n * fourier (n : ℤ) α‖ := by
      simpa only [norm_mul, hfourier, mul_one] using ha
    calc ‖expSum a α‖ ≤ ∑' n : ℕ, ‖a n * fourier (n : ℤ) α‖ := norm_tsum_le_tsum_norm hs
      _ = ∑' n : ℕ, ‖a n‖ := by simp only [norm_mul, hfourier, mul_one]
  refine Integrable.mono' (g := fun _ : AddCircle (1 : ℝ) => (∑' n, ‖a n‖) ^ 2)
    (integrable_const _) (hcont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with α
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound α) 2
