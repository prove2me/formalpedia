-- Prove2me | solution 1 for IDPDilation.theorem_2_log_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:58:02.702865+00:00
-- url     : https://prove2.me/submissions/6284380f-157c-46fe-8b81-d29d7e75b906

import Mathlib

theorem solution (s Δ D : ℝ) (hs : 1 ≤ s) (hΔ : 1 ≤ Δ) (hD : 1 ≤ D) :
    Real.logb 2 ((1 + 2 * s * Δ) * D) ≤ 2 + Real.logb 2 s + Real.logb 2 Δ + Real.logb 2 D := by
  have hs0 : 0 < s := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hD0 : 0 < D := by linarith
  have h1 : (1 + 2 * s * Δ) * D ≤ 4 * s * Δ * D := by
    have : 1 ≤ s * Δ := by nlinarith
    nlinarith
  have hpos : 0 < (1 + 2 * s * Δ) * D := by positivity
  calc Real.logb 2 ((1 + 2 * s * Δ) * D) ≤ Real.logb 2 (4 * s * Δ * D) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = Real.logb 2 4 + Real.logb 2 s + Real.logb 2 Δ + Real.logb 2 D := by
        rw [Real.logb_mul (by positivity) hD0.ne', Real.logb_mul (by positivity) hΔ0.ne',
          Real.logb_mul (by norm_num) hs0.ne']
    _ = 2 + Real.logb 2 s + Real.logb 2 Δ + Real.logb 2 D := by
        congr 3
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
