-- Prove2me | solution 2 for WorkbookSource.problem_33186
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.766483+00:00
-- url     : https://prove2.me/submissions/9b7dc598-3064-4609-92b1-fd80aebc5a46

import Mathlib
open Complex
theorem solution (z : ℂ) (n : ℤ) : ‖z^n‖ = ‖z‖^n := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
