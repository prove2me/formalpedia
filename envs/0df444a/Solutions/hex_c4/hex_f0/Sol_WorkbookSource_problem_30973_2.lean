-- Prove2me | solution 2 for WorkbookSource.problem_30973
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.903483+00:00
-- url     : https://prove2.me/submissions/91adaba1-15ac-416b-b884-64adcf8d9761

import Mathlib
open Real Nat
theorem solution : 31 ^ 11 < 17 ^ 14 := by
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
