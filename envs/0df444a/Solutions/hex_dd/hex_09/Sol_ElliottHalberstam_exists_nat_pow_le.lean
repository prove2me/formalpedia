-- Prove2me | solution 1 for ElliottHalberstam.exists_nat_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:36.011973+00:00
-- url     : https://prove2.me/submissions/a5e7740e-4ffd-4dab-a937-3150406b058d

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2 ∧ (M : ℝ) ≤ 4 * Real.log (8 * B) + 2 := by
  have hL : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
  refine ⟨⌈4 * Real.log (8 * B)⌉₊ + 1, by omega, ?_, ?_⟩
  · set M := ⌈4 * Real.log (8 * B)⌉₊ + 1 with hM
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    have h2 : (3 / 4 : ℝ) ^ M ≤ Real.exp (-Real.log (8 * B)) := by
      calc (3 / 4 : ℝ) ^ M ≤ Real.exp (-(1 / 4)) ^ M := pow_le_pow_left₀ (by norm_num) h1 M
        _ = Real.exp (M * -(1 / 4)) := (Real.exp_nat_mul _ M).symm
        _ ≤ Real.exp (-Real.log (8 * B)) := by
            refine Real.exp_le_exp.mpr ?_
            have : 4 * Real.log (8 * B) ≤ M := by
              rw [hM]; push_cast; linarith [Nat.le_ceil (4 * Real.log (8 * B))]
            linarith
    rw [Real.exp_neg, Real.exp_log (by linarith)] at h2
    calc 4 * B * (3 / 4 : ℝ) ^ M ≤ 4 * B * (8 * B)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 1 / 2 := by field_simp; norm_num
  · push_cast
    have := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
    linarith
