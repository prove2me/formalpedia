-- Prove2me | solution 1 for YM194Core.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:56:52.346541+00:00
-- url     : https://prove2.me/submissions/79d29481-f616-4a26-9546-d27765e82590

import Theorems.hex_b2.hex_25.Thm_YM194Core_succ_mul_c
import Theorems.hex_e2.hex_5e.Thm_YM194Core_zero_mul_c

open YM194Core

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_c a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_c b a).symm
