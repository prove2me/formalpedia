-- Prove2me | solution 1 for Helfgott.sqrt_pi_bounds_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:41:06.270432+00:00
-- url     : https://prove2.me/submissions/eb58ea07-ff72-4bc1-8bfa-bb36d2da2bdf

import Mathlib
open Real MeasureTheory Set Filter
open scoped Real

theorem solution : 1.77245 ≤ √π ∧ √π ≤ 1.77246 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; have := Real.pi_gt_d6; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d6; nlinarith
