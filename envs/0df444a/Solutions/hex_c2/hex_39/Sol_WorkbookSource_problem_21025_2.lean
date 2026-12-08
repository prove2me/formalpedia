-- Prove2me | solution 2 for WorkbookSource.problem_21025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.990234+00:00
-- url     : https://prove2.me/submissions/747e0fea-b424-462a-aa4d-9cb8417fb707

import Mathlib
open Real Nat
theorem solution : (8 * 4 + 2) - (8 + 4 * 2) = 18 := by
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
