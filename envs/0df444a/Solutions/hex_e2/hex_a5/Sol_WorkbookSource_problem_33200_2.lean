-- Prove2me | solution 2 for WorkbookSource.problem_33200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.782479+00:00
-- url     : https://prove2.me/submissions/6e6cf6df-5d12-442a-b3be-dc58758de77e

import Mathlib
open Real Nat
theorem solution : 2 ^ 19 < 3 ^ 12 := by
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
