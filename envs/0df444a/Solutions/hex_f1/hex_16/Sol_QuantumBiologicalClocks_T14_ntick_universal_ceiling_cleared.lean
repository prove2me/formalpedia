-- Prove2me | solution 1 for QuantumBiologicalClocks.T14_ntick_universal_ceiling_cleared
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:15:46.115565+00:00
-- url     : https://prove2.me/submissions/ff75e047-9cb7-4946-ad06-4b63e64c6556

import Theorems.hex_57.hex_ee.Thm_QuantumBiologicalClocks_T13_amgm_exact_equality_deficit
import Theorems.hex_15.hex_5a.Thm_QuantumBiologicalClocks_sq_nonneg

open QuantumBiologicalClocks

theorem solution (a y : Int) (ha : 0 ≤ a) :
    (1 + 3 * a) * ((1 + a + y) * (1 + a + y))
      ≤ 4 * (1 + a) * ((1 + a + y) * (1 + a + y) - (3 + a) * y) := by
  have h1 : 4 * (1 + a) * ((1 + a + y) * (1 + a + y) - (3 + a) * y)
      - (1 + 3 * a) * ((1 + a + y) * (1 + a + y))
      = (3 + a) * ((1 + a + y) * (1 + a + y) - 4 * (1 + a) * y) := by
    rw [Int.mul_sub, Int.mul_sub]
    have c1 : 4 * (1 + a) * ((1 + a + y) * (1 + a + y))
        - (1 + 3 * a) * ((1 + a + y) * (1 + a + y))
        = (3 + a) * ((1 + a + y) * (1 + a + y)) := by
      rw [← Int.sub_mul]
      have : 4 * (1 + a) - (1 + 3 * a) = 3 + a := by omega
      rw [this]
    have c2 : 4 * (1 + a) * ((3 + a) * y) = (3 + a) * (4 * (1 + a) * y) := by
      rw [← Int.mul_assoc, Int.mul_comm (4 * (1 + a)) (3 + a), Int.mul_assoc, Int.mul_assoc]
    omega
  rw [T13_amgm_exact_equality_deficit a y] at h1
  have hpos : 0 ≤ (3 + a) * ((y - (1 + a)) * (y - (1 + a))) :=
    Int.mul_nonneg (by omega) (sq_nonneg (y - (1 + a)))
  omega
