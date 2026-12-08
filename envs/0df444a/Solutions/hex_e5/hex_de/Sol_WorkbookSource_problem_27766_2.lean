-- Prove2me | solution 2 for WorkbookSource.problem_27766
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:21.348241+00:00
-- url     : https://prove2.me/submissions/cf84af68-f9fe-4d97-a68d-df09048eb0da

import Mathlib
open Real Nat
theorem solution (a b c d e : ℝ) : (a + b + c + d + e) ^ 2 - (5 / 2) * (a * (b + c) + b * (c + d) + c * (d + e) + d * (e + a) + e * (a + b))  = (1 / 16) * (4 * e - d - c - b - a) ^ 2 + (15 / 144) * (3 * d - c - b - a) ^ 2 + (5 / 24) * (2 * c - b - a) ^ 2 + (5 / 8) * (b - a) ^ 2 := by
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
