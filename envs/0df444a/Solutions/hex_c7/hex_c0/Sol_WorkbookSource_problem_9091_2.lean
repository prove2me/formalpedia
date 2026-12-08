-- Prove2me | solution 2 for WorkbookSource.problem_9091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:15.273971+00:00
-- url     : https://prove2.me/submissions/b57c3b32-1780-4f0a-bcba-11dfb226c465

import Mathlib
open Real Nat
theorem solution (x : ℝ) : (1 / 4) * (π ^ 2 / 8 - 2 * (π / 8)) = π ^ 2 / 32 - π / 16 := by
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
