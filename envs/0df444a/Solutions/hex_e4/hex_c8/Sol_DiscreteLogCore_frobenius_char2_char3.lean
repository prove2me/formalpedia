-- Prove2me | solution 1 for DiscreteLogCore.frobenius_char2_char3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:14:10.596503+00:00
-- url     : https://prove2.me/submissions/ee0faba5-b737-4dcc-84f7-7bbf322d6141

import Definitions.hex_47.hex_08.Def_DiscreteLogCore_9V5R3K

open DiscreteLogCore

theorem solution (x y : Int) :
    ((x + y) * (x + y) - (x * x + y * y)) % 2 = 0 ∧
    ((x + y) * (x + y) * (x + y) - (x * x * x + y * y * y)) % 3 = 0 := by
  have hsq : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  constructor
  · have h2 : (x + y) * (x + y) - (x * x + y * y) = 2 * (x * y) := by rw [hsq]; omega
    rw [h2]; exact Int.mul_emod_right 2 (x * y)
  · have hcu : (x + y) * (x + y) * (x + y) - (x * x * x + y * y * y) = 3 * (x * x * y + x * y * y) := by
      rw [hsq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : 2 * (x * y) * x = 2 * (x * x * y) := by
        calc 2 * (x * y) * x = 2 * (x * y * x) := Int.mul_assoc 2 (x * y) x
          _ = 2 * (x * (y * x)) := by rw [Int.mul_assoc x y x]
          _ = 2 * (x * (x * y)) := by rw [Int.mul_comm y x]
          _ = 2 * (x * x * y) := by rw [Int.mul_assoc x x y]
      have t2 : 2 * (x * y) * y = 2 * (x * y * y) := by
        rw [Int.mul_assoc 2 (x * y) y]
      have t3 : y * y * x = x * y * y := by
        calc y * y * x = x * (y * y) := Int.mul_comm (y * y) x
          _ = x * y * y := (Int.mul_assoc x y y).symm
      rw [t1, t2, t3]; omega
    rw [hcu]; exact Int.mul_emod_right 3 (x * x * y + x * y * y)
