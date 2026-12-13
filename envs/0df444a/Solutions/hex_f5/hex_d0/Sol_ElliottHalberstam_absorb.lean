-- Prove2me | solution 1 for ElliottHalberstam.absorb
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.744008+00:00
-- url     : https://prove2.me/submissions/696db807-3eb0-4697-91af-492d186a7208

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution (k : ℕ) {β A : ℝ} (hβ : β < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      Real.log x ^ k * x ^ β ≤ C * (x / Real.log x ^ A) := by
  obtain ⟨K, hK, hb⟩ := exists_polylog_le_rpow (B := (k : ℝ) + A) (δ := 1 - β)
    (by positivity) (by linarith)
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := hb x (by linarith)
  have h2 : Real.log x ^ ((k : ℝ) + A) ≤ (2 + Real.log x) ^ ((k : ℝ) + A) :=
    Real.rpow_le_rpow hL.le (by linarith) (by positivity)
  have h3 : Real.log x ^ ((k : ℝ) + A) = Real.log x ^ k * Real.log x ^ A := by
    rw [Real.rpow_add hL, Real.rpow_natCast]
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  have h4 : x ^ (1 - β) * x ^ β = x := by
    rw [← Real.rpow_add hx0]; simp
  rw [mul_div_assoc', le_div_iff₀ hLA]
  calc Real.log x ^ k * x ^ β * Real.log x ^ A
      = (Real.log x ^ k * Real.log x ^ A) * x ^ β := by ring
    _ ≤ (K * x ^ (1 - β)) * x ^ β := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg hx0.le β)
    _ = K * x := by rw [mul_assoc, h4]
