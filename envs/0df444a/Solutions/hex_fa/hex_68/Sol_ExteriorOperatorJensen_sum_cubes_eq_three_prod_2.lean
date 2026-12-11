-- Prove2me | solution 2 for ExteriorOperatorJensen.sum_cubes_eq_three_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:07:33.466906+00:00
-- url     : https://prove2.me/submissions/b149041b-4aee-446c-bece-8a75b59f783b

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (x y z : Int) (h : x + y + z = 0) :
    x * x * x + y * y * y + z * z * z = 3 * (x * (y * z)) := by
  have hz : z = -(x + y) := by omega
  subst hz
  have h3 : (-(x + y)) * (-(x + y)) * (-(x + y))
      = -(x * x * x + y * y * y + 3 * (x * (x * y)) + 3 * (x * (y * y))) := by
    have p1 : (-(x + y)) * (-(x + y)) = (x + y) * (x + y) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [p1, Int.mul_neg]
    have p2 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [p2, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have a1 : x * x * y = x * (x * y) := Int.mul_assoc x x y
    have a2 : 2 * (x * y) * x = 2 * (x * (x * y)) := by
      rw [Int.mul_assoc, Int.mul_comm (x * y) x]
    have a3 : 2 * (x * y) * y = 2 * (x * (y * y)) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    have a4 : y * y * x = x * (y * y) := Int.mul_comm (y * y) x
    omega
  have hR : 3 * (x * (y * (-(x + y)))) = -(3 * (x * (x * y)) + 3 * (x * (y * y))) := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_add, Int.mul_add, Int.mul_add]
    have c1 : y * x = x * y := Int.mul_comm y x
    rw [c1]
  omega
