-- Prove2me | solution 1 for YM188.my_zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:40:48.591044+00:00
-- url     : https://prove2.me/submissions/49b876be-957c-4463-bf55-c9d2ba3612bb

import Theorems.hex_3c.hex_25.Thm_YM188_my_mul_succ

open YM188

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | Nat.succ n => Eq.trans (my_mul_succ 0 n) (solution n)
