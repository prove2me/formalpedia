-- Prove2me | solution 1 for YM228.mul_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:20:34.775431+00:00
-- url     : https://prove2.me/submissions/2139c083-1d75-470f-9c9c-e4ea8611c541

import Theorems.hex_5b.hex_7b.Thm_YM228_succ_mul_z
import Theorems.hex_3d.hex_ab.Thm_YM228_zero_mul_z

open YM228

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_z a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_z b a).symm
