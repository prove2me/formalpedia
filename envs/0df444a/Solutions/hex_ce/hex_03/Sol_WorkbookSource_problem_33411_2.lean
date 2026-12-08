-- Prove2me | solution 2 for WorkbookSource.problem_33411
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.953149+00:00
-- url     : https://prove2.me/submissions/24966960-1b7f-4a4b-9aa7-bc8601fadab1

import Mathlib
open Real Nat
theorem solution : (101^50) > (100^50 + 99^50) := by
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
