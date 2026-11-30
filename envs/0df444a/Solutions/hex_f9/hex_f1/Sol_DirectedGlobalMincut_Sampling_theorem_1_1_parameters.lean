-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.theorem_1_1_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:15:37.094722+00:00
-- url     : https://prove2.me/submissions/bc984273-bb31-47cb-bfdd-1ad9e8311b2b

import Mathlib

theorem solution (lam C : ℝ) (hlam : 0 < lam) (hC1 : lam ≤ C) (hC2 : C ≤ 5 / 4 * lam)
    (n : ℕ) :
    4 / 5 * C ≤ lam ∧ lam < 4 / 3 * (4 / 5 * C) ∧ 16 * n ≤ 2 ^ Nat.clog 2 (16 * n) ∧
      lam / (4 / 5 * C) + (2 : ℝ)⁻¹ ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 3 / 2 := by
  have hC : 0 < C := lt_of_lt_of_le hlam hC1
  have ht : 16 * n ≤ 2 ^ Nat.clog 2 (16 * n) := Nat.le_pow_clog (by norm_num) _
  refine ⟨by linarith, by linarith, ht, ?_⟩
  have h1 : lam / (4 / 5 * C) ≤ 5 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : (2 : ℝ)⁻¹ ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 1 / 16 := by
    have : (16 * n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (16 * n) := by exact_mod_cast ht
    rw [inv_pow]
    have hpos : (0 : ℝ) < 2 ^ Nat.clog 2 (16 * n) := by positivity
    rw [inv_mul_lt_iff₀ hpos]; nlinarith
  linarith
