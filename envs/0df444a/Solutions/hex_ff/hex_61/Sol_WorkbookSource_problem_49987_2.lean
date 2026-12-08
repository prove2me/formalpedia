-- Prove2me | solution 2 for WorkbookSource.problem_49987
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:15.258931+00:00
-- url     : https://prove2.me/submissions/a2f0e763-c0fe-473a-a06e-c644c300abc5

import Mathlib
open Real Nat
theorem solution (x : ℝ) : 9 * Real.cos x - 12 * Real.cos x = -3 * Real.cos x := by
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
