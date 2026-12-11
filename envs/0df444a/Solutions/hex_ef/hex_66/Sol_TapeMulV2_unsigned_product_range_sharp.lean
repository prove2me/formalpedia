-- Prove2me | solution 1 for TapeMulV2.unsigned_product_range_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:01:42.55371+00:00
-- url     : https://prove2.me/submissions/86f0acfb-ddd0-4804-a058-289568cdbec4

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (n a b M : Nat)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hM : (2 ^ n - 1) ^ 2 < M) :
    a * b < M := by
  have ha' : a ≤ 2 ^ n - 1 := Nat.le_sub_one_of_lt ha
  have hb' : b ≤ 2 ^ n - 1 := Nat.le_sub_one_of_lt hb
  have hmul : a * b ≤ (2 ^ n - 1) * (2 ^ n - 1) := Nat.mul_le_mul ha' hb'
  have hsq : (2 ^ n - 1) ^ 2 = (2 ^ n - 1) * (2 ^ n - 1) := Nat.pow_two _
  omega
