-- Prove2me | solution 2 for TapeMulV2.neg_one_pow_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:47:39.322935+00:00
-- url     : https://prove2.me/submissions/74a472b7-da87-478c-89f6-beead1ac4567

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (k : Nat) : (-1 : Int) ^ (2 * k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h, Int.pow_succ, Int.pow_succ, ih]
      decide
