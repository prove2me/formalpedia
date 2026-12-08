-- Prove2me | solution 2 for WorkbookSource.problem_22040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.204786+00:00
-- url     : https://prove2.me/submissions/c563c6c2-5b86-479a-9dd9-22a9a16b0c05

import Mathlib
open Real Nat
theorem solution : 2 ^ 845 > 3 ^ 362 := by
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
