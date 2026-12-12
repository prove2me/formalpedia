-- Prove2me | solution 2 for TapeMulV2.discrete_amgm_exchange
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:00:02.581349+00:00
-- url     : https://prove2.me/submissions/69693ebd-14e4-4774-9500-cbbee202927e

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) (h : a + 2 ≤ b) :
    a * b < (a + 1) * (b - 1) := by
  have hb1 : 1 ≤ b := by omega
  have heq : (a + 1) * (b - 1) + (a + 1) = (a + 1) * b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb1]
  have heq2 : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]
  omega
