-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LFunction_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.418345+00:00
-- url     : https://prove2.me/submissions/c147ef15-57e6-401e-bfa7-f90d33b10edd

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_9f.hex_61.Thm_ElliottHalberstam_exists_norm_LSeries_char_le_zero
import Theorems.hex_b2.hex_fb.Thm_ElliottHalberstam_exists_norm_LFunction_one_sub_le

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ 1‖ ≤ C * (1 + Real.log q) ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_LSeries_char_le_zero
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_LFunction_one_sub_le
  refine ⟨2 * C₀ + C₁, by linarith, fun q _ χ hχ ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  have ha := h₀ q χ hχ 2 (by simp)
  have hb := h₁ q χ hχ 2 (by simp) (by simp) (by simp)
  have hn : ‖(2 : ℂ) - 1‖ = 1 := by norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn, mul_one] at hb
  rw [hn2] at ha
  have hlog2 : Real.log (q * 2) ≤ 1 + Real.log q := by
    rw [Real.log_mul (by linarith) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hsq : 1 + Real.log q ≤ (1 + Real.log q) ^ 2 := by nlinarith
  have h3 : ‖LFunction χ 1‖ ≤ ‖LSeries (fun n : ℕ ↦ χ n) 2‖
      + ‖LSeries (fun n : ℕ ↦ χ n) 2 - LFunction χ 1‖ := by
    have := norm_sub_le (LSeries (fun n : ℕ ↦ χ n) 2)
      (LSeries (fun n : ℕ ↦ χ n) 2 - LFunction χ 1)
    simpa using this
  have h4 : C₀ * (1 + Real.log (q * 2)) ≤ 2 * C₀ * (1 + Real.log q) ^ 2 := by
    have : 1 + Real.log (q * 2) ≤ 2 * (1 + Real.log q) ^ 2 := by linarith
    calc C₀ * (1 + Real.log (q * 2)) ≤ C₀ * (2 * (1 + Real.log q) ^ 2) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 2 * C₀ * (1 + Real.log q) ^ 2 := by ring
  calc ‖LFunction χ 1‖ ≤ 2 * C₀ * (1 + Real.log q) ^ 2 + C₁ * (1 + Real.log q) ^ 2 := by
        linarith
    _ = (2 * C₀ + C₁) * (1 + Real.log q) ^ 2 := by ring
