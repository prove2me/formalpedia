-- Prove2me | solution 1 for QuantumChemotaxis.T36_unified_nogo_c_sat_le_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:04:06.207895+00:00
-- url     : https://prove2.me/submissions/e34e6d6b-d9f2-4705-a46f-27672da29744

import Mathlib.Tactic

theorem solution (A d : Int) (hA : 1 ≤ A) :
    (2 ≤ A → 2 * (A * A - d * d) ≤ A * (A * A + d * d)) ∧
    (1 ≤ d * d → 2 * (A * A - d * d) < A * (A * A + d * d)) := by
  constructor
  · intro h; nlinarith [sq_nonneg d, sq_nonneg (A-1), mul_nonneg (sq_nonneg d) (by linarith : (0:Int) ≤ A - 2), mul_nonneg (sq_nonneg A) (by linarith : (0:Int) ≤ A - 2)]
  · intro h; nlinarith [sq_nonneg d, sq_nonneg (A-1), mul_nonneg (sq_nonneg d) (by linarith : (0:Int) ≤ A - 1), mul_nonneg (sq_nonneg A) (by linarith : (0:Int) ≤ A - 1), mul_nonneg (by linarith : (0:Int) ≤ A - 1) (by linarith : (0:Int) ≤ d*d - 1)]
