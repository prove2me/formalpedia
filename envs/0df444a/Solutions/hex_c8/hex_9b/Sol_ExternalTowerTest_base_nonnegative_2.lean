-- Prove2me | solution 2 for ExternalTowerTest.base_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:32:22.173586+00:00
-- url     : https://prove2.me/submissions/64f1927f-39ca-4760-8b9a-91893b465103

import Mathlib
open Filter Topology
theorem solution : 0 ≤ ((1 + (2 : ℝ)^0)/2) ∧ 0 ≤ ((1 - (2 : ℝ)^0)/2) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
