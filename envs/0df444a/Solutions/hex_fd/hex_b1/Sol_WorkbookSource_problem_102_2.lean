-- Prove2me | solution 2 for WorkbookSource.problem_102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:11.145619+00:00
-- url     : https://prove2.me/submissions/1ce9f2a2-bb6a-4cbc-a6da-a85746ab4e2e

import Mathlib
open Real Nat
theorem solution (p : ℝ)
  (h₀ : 8 * p^2 - 8 * p - 3 ≠ 0)
  (h₁ : 3 - (4 * p + 3) ≠ 0) :
  (3 - (4 * p + 3)) / (8 * p^2 - 8 * p - 3) = (-4 * p) / (8 * p^2 - 8 * p - 3) := by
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
