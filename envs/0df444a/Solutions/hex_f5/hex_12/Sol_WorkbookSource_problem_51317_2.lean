-- Prove2me | solution 2 for WorkbookSource.problem_51317
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:14.240161+00:00
-- url     : https://prove2.me/submissions/2af8923e-a800-42be-9de5-702ae23482be

import Mathlib
open Real Nat
theorem solution (a : ℝ) :
  4 * a^2 + 8 * a + 1 = 4 * (a + 1)^2 - 3 := by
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
