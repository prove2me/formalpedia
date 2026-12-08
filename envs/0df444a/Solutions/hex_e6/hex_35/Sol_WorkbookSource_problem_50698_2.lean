-- Prove2me | solution 2 for WorkbookSource.problem_50698
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:15.751517+00:00
-- url     : https://prove2.me/submissions/798c680e-ba33-4a51-af64-bdb423b03a40

import Mathlib
open Real Nat
theorem solution :
  Nat.factorial 4 / (Nat.factorial 2 * Nat.factorial 2) = 6 := by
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
