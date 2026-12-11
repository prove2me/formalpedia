-- Prove2me | solution 1 for TapeMulV2.mersenne_gcd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:03:34.236061+00:00
-- url     : https://prove2.me/submissions/281c9b6e-86d8-4ca6-bccd-410e47c721c2

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_3c.hex_45.Thm_TapeMulV2_gcd_pow2_sub_one_mod

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  match b with
  | 0 => simp
  | k + 1 =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have hgcd : Nat.gcd a (k + 1) = Nat.gcd (k + 1) (a % (k + 1)) := by
        rw [Nat.gcd_comm a (k + 1), Nat.gcd_rec, Nat.gcd_comm]
      rw [gcd_pow2_sub_one_mod a (k + 1) hpos, Nat.gcd_comm (2 ^ (a % (k + 1)) - 1), hgcd]
      exact solution (k + 1) (a % (k + 1))
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos k)
