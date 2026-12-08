-- Prove2me | solution 2 for BranchRepairs.small_range_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:09.444315+00:00
-- url     : https://prove2.me/submissions/5f0f701c-20f2-4a4c-96de-62b22cac65fc

import Mathlib
open Filter Topology
theorem solution :
    (9*24 : ℝ) * (1/(10000:ℝ)^2 + 1/(10000:ℝ)^3) < 1/2 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
