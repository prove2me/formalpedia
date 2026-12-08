-- Prove2me | solution 2 for WorkbookSource.problem_31990
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.287657+00:00
-- url     : https://prove2.me/submissions/6d8453af-48f9-42e3-ac38-45ba5974de71

import Mathlib
open Real Nat
theorem solution : (100:ℝ)^101 > 101^100 := by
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
