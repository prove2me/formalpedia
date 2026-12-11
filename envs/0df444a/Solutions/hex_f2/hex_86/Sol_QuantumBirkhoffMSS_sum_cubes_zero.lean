-- Prove2me | solution 1 for QuantumBirkhoffMSS.sum_cubes_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:38:01.594328+00:00
-- url     : https://prove2.me/submissions/e8137097-5189-4a5c-8da9-1c2918b7508b

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (x y : Int) :
    x * x * x + y * y * y + (-(x + y)) * (-(x + y)) * (-(x + y)) =
    3 * x * y * (-(x + y)) := by
  have h1 : (-(x + y)) * (-(x + y)) = x * x + 2 * (x * y) + y * y := by
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  have h2 : (x * x + 2 * (x * y) + y * y) * (-(x + y)) =
      -(x * x * x + 3 * (x * x * y) + 3 * (x * (y * y)) + y * y * y) := by
    rw [Int.mul_neg, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have a1 : 2 * (x * y) * x = 2 * (x * x * y) := by
      rw [Int.mul_assoc 2, Int.mul_assoc x y x, Int.mul_comm y x, ← Int.mul_assoc x x y]
    have a2 : 2 * (x * y) * y = 2 * (x * (y * y)) := by
      rw [Int.mul_assoc 2, Int.mul_assoc x y y]
    have a3 : y * y * x = x * (y * y) := Int.mul_comm (y * y) x
    rw [a1, a2, a3]; omega
  have h3 : 3 * x * y * (-(x + y)) = -(3 * (x * x * y) + 3 * (x * (y * y))) := by
    rw [Int.mul_neg, Int.mul_add]
    have a1 : 3 * x * y * x = 3 * (x * x * y) := by
      rw [Int.mul_assoc 3 x y, Int.mul_assoc 3 (x * y) x, Int.mul_assoc x y x,
          Int.mul_comm y x, ← Int.mul_assoc x x y]
    have a2 : 3 * x * y * y = 3 * (x * (y * y)) := by
      rw [Int.mul_assoc 3 x y, Int.mul_assoc 3 (x * y) y, Int.mul_assoc x y y]
    rw [a1, a2]
  rw [h1, h2, h3]; omega
