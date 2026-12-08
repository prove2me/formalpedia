-- Prove2me | solution 2 for WorkbookSource.problem_22623
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:32.978006+00:00
-- url     : https://prove2.me/submissions/3ed1321a-6d7d-43dc-84c4-339d8215e175

import Mathlib
open Real Nat
theorem solution (a b c d : ℝ) : (Real.log b / Real.log a) * (Real.log d / Real.log c) = (Real.log d / Real.log a) * (Real.log b / Real.log c) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
