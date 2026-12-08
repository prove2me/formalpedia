-- Prove2me | solution 2 for WorkbookSource.problem_40082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:34.936402+00:00
-- url     : https://prove2.me/submissions/85d7ab06-1bd0-458b-a22a-28322af4f36c

import Mathlib
open Real Nat
theorem solution {a b c : ℝ} : (a^2 / b^3 - 1 / a) + (b^2 / c^3 - 1 / b) + (c^2 / a^3 - 1 / c) = (a^2 / b^3 - 1 / b) + (b^2 / c^3 - 1 / c) + (c^2 / a^3 - 1 / a) := by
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
