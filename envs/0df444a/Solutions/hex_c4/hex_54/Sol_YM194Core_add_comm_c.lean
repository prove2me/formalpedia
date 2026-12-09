-- Prove2me | solution 1 for YM194Core.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:56:02.475784+00:00
-- url     : https://prove2.me/submissions/fe5450d5-7ebe-4129-b0ed-4628112ef3d2

import Theorems.hex_99.hex_79.Thm_YM194Core_succ_add_c
import Theorems.hex_82.hex_96.Thm_YM194Core_zero_add_c

open YM194Core

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_c a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_c b a).symm
