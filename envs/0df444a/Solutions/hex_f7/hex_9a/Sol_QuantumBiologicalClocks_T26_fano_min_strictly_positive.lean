-- Prove2me | solution 1 for QuantumBiologicalClocks.T26_fano_min_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:37.651876+00:00
-- url     : https://prove2.me/submissions/4f0aa996-71ec-4f95-96bb-14edcb8585a2

import Mathlib.Tactic

theorem solution (p q a : Int) (hp : 0 < p) (hpq : p ≤ q) (ha : 0 ≤ a) :
    0 < 4 * (1 + a) * (q * q) - (3 + a) * (p * p) := by
  have hq : 0 < q := by linarith
  have h : p * p ≤ q * q := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0:Int) ≤ 3 + a) (sub_nonneg.2 h), mul_pos (by linarith : (0:Int) < 1 + 3 * a) (mul_pos hq hq)]
