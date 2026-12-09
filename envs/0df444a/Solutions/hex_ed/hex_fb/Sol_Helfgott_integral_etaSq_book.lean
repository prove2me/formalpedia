-- Prove2me | solution 1 for Helfgott.integral_etaSq_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:40:22.664898+00:00
-- url     : https://prove2.me/submissions/36743bc0-4c0d-493a-9f2b-147edad7f777

import Mathlib
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
open Real MeasureTheory Set Filter
open scoped Real




/-- `∫₀^∞ η² = 3√π/8`. -/

theorem integral_rpow_exp_sq {q : ℝ} (hq : -1 < q) :
    ∫ v in Ioi (0:ℝ), v ^ q * Real.exp (-v ^ (2:ℝ)) = (1 / 2) * Real.Gamma ((q + 1) / 2) :=
  integral_rpow_mul_exp_neg_rpow (by norm_num) hq

theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]; ring

theorem etaSq_eq {v : ℝ} (_hv : 0 < v) : Helfgott.etaSq v = v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
  have h1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have h2 : Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Helfgott.etaSq, mul_pow, h1, h2, Real.rpow_two, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- `∫₀^∞ η² = 3√π/8`. -/
theorem solution : ∫ v in Ioi (0:ℝ), Helfgott.etaSq v = 3 * √π / 8 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => etaSq_eq hv,
    integral_rpow_exp_sq (by norm_num)]
  norm_num [Gamma_five_halves]; ring
