-- Prove2me | solution 2 for WorkbookSource.problem_5422
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.783489+00:00
-- url     : https://prove2.me/submissions/9dbb6170-2210-4726-a2d5-d27441305eb8

import Mathlib
open Real Nat
theorem solution : (1 / 2 : ℚ) * (1 / 2) * (1 / 4) = (1 / 16) := by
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
