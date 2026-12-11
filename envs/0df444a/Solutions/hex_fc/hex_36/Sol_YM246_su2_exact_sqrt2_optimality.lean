-- Prove2me | solution 1 for YM246.su2_exact_sqrt2_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:41:15.547008+00:00
-- url     : https://prove2.me/submissions/9a126bec-f2be-4259-9289-b1ea1f376af8

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (p q : Int) :
    (128 * p * p + q * q) * (128 * p * p + q * q) - 512 * p * p * q * q =
      (128 * p * p - q * q) * (128 * p * p - q * q) := by
  let x := 128 * p * p
  let y := q * q
  have h1 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  have h2 : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
    omega
  have h3 : 4 * (x * y) = 512 * p * p * q * q := by
    change 4 * ((128 * p * p) * (q * q)) = 512 * p * p * q * q
    have h4 : 4 * ((128 * p * p) * (q * q)) = (4 * 128) * (p * p * (q * q)) := by
      simp only [Int.mul_assoc]
    have h5 : 512 * p * p * q * q = 512 * (p * p * (q * q)) := by
      simp only [Int.mul_assoc]
    rw [h4, h5]; rfl
  change (x + y) * (x + y) - 512 * p * p * q * q = (x - y) * (x - y)
  omega
