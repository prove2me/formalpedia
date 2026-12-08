-- Prove2me | solution 2 for cyclotomic_three_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:15.406586+00:00
-- url     : https://prove2.me/submissions/e69fb80f-780e-4ff6-8e24-f06e926bae94

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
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
