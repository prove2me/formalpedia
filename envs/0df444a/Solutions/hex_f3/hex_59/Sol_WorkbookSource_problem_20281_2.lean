-- Prove2me | solution 2 for WorkbookSource.problem_20281
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.283558+00:00
-- url     : https://prove2.me/submissions/8f07396d-84fa-4660-a8a7-caf530b11965

import Mathlib
open Real Nat
theorem solution : 100^117 > 117^100 := by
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
