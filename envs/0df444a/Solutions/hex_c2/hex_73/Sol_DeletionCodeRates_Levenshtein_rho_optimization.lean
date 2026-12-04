-- Prove2me | solution 1 for DeletionCodeRates.Levenshtein.rho_optimization
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:20:22.95415+00:00
-- url     : https://prove2.me/submissions/e5871edc-ae16-4afb-b3bb-876871298630

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

set_option autoImplicit false

namespace DCRAux

lemma key (y ρ : ℝ) (hy : 0 < y) (h0 : 0 < ρ) (h1 : ρ < 1) :
    -(ρ * Real.log ρ) - (1 - ρ) * Real.log (1 - ρ) + ρ * Real.log y ≤ Real.log (1 + y) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have ha : 0 < ρ * (1 + y) / y := by positivity
  have hb : 0 < (1 - ρ) * (1 + y) := by positivity
  have la := Real.one_sub_inv_le_log_of_pos ha
  have lb := Real.one_sub_inv_le_log_of_pos hb
  rw [Real.log_div (by positivity) hy.ne', Real.log_mul h0.ne' hy1.ne'] at la
  rw [Real.log_mul h1ρ.ne' hy1.ne'] at lb
  have e1 : ρ * (1 - (ρ * (1 + y) / y)⁻¹) = ρ - y / (1 + y) := by
    field_simp
  have e2 : (1 - ρ) * (1 - ((1 - ρ) * (1 + y))⁻¹) = (1 - ρ) - 1 / (1 + y) := by
    field_simp
  have e3 : y / (1 + y) + 1 / (1 + y) = 1 := by rw [← add_div, add_comm, div_self hy1.ne']
  have m1 := mul_le_mul_of_nonneg_left la h0.le
  have m2 := mul_le_mul_of_nonneg_left lb h1ρ.le
  rw [e1] at m1
  rw [e2] at m2
  nlinarith

end DCRAux

theorem solution (y : ℝ) (hy : 0 < y) :
    IsGreatest ((fun ρ : ℝ => WildeQIT.binaryEntropy ρ + ρ * Real.logb 2 y) '' Set.Ioo 0 1)
      (Real.logb 2 (1 + y)) ∧
    WildeQIT.binaryEntropy (y / (1 + y)) + y / (1 + y) * Real.logb 2 y = Real.logb 2 (1 + y) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy1 : 0 < 1 + y := by linarith
  have hr0 : 0 < y / (1 + y) := by positivity
  have hr1 : y / (1 + y) < 1 := by rw [div_lt_one hy1]; linarith
  have hval : WildeQIT.binaryEntropy (y / (1 + y)) + y / (1 + y) * Real.logb 2 y = Real.logb 2 (1 + y) := by
    unfold WildeQIT.binaryEntropy
    have e1 : 1 - y / (1 + y) = 1 / (1 + y) := by field_simp; ring
    rw [e1, Real.logb_div hy.ne' hy1.ne', one_div, Real.logb_inv]
    have h3 : y * (1 + y)⁻¹ + (1 + y)⁻¹ = 1 := by field_simp; ring
    linear_combination Real.logb 2 (1 + y) * h3
  refine ⟨⟨⟨y / (1 + y), ⟨hr0, hr1⟩, hval⟩, ?_⟩, hval⟩
  rintro _ ⟨ρ, ⟨h0, h1⟩, rfl⟩
  have k := DCRAux.key y ρ hy h0 h1
  unfold WildeQIT.binaryEntropy
  simp only [Real.logb]
  rw [show -(ρ * (Real.log ρ / Real.log 2)) - (1 - ρ) * (Real.log (1 - ρ) / Real.log 2)
      + ρ * (Real.log y / Real.log 2)
      = (-(ρ * Real.log ρ) - (1 - ρ) * Real.log (1 - ρ) + ρ * Real.log y) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right k hl2.le
