-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.inversion_time_le_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:13:30.507275+00:00
-- url     : https://prove2.me/submissions/23733df0-4b40-4f0f-b7d8-d568c896dcb1

import Mathlib
set_option autoImplicit false
theorem solution (n ε p : ℝ) (hn : 1 ≤ n) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hlog : 1 ≤ Real.log n) (hp : n ^ (2 - (1 / 2 - ε)) * Real.log n ^ 3 ≤ p) :
    n ^ (2 * ε) ≤ p ∧ n ^ (2 * ε) ≤ 2 * p := by
  have h1 : n ^ (2 * ε) ≤ n ^ (2 - (1 / 2 - ε)) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h3 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ hlog
  have hpos : 0 ≤ n ^ (2 - (1 / 2 - ε)) := Real.rpow_nonneg (by linarith) _
  have h2 : n ^ (2 - (1 / 2 - ε)) ≤ n ^ (2 - (1 / 2 - ε)) * Real.log n ^ 3 := by
    nlinarith
  have hT : n ^ (2 * ε) ≤ p := le_trans h1 (le_trans h2 hp)
  have hT0 : 0 ≤ n ^ (2 * ε) := Real.rpow_nonneg (by linarith) _
  exact ⟨hT, by linarith⟩
