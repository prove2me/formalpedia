-- Prove2me | solution 2 for WorkbookSource.problem_41598
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:23.484487+00:00
-- url     : https://prove2.me/submissions/d601afed-b818-47ba-9f2d-c135951a8ce5

import Mathlib
open Real Nat
theorem solution (x : ℝ) : 2 * (1 - 2 * Real.sin x ^ 2) + 2 * Real.sin x = 9 / 4 - 4 * (Real.sin x - 1 / 4) ^ 2 := by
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
