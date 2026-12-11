-- Prove2me | solution 2 for QuantumImmunology.T16_burg_dissipation_cauchy_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:54:45.507768+00:00
-- url     : https://prove2.me/submissions/248da15a-94c1-4a46-bfa0-392e324e7b4b

import Theorems.hex_85.hex_80.Thm_QuantumImmunology_sq_nonneg
import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (l1 l2 : Int) :
    4 * (l1 * l2) ≤ (l1 + l2) * (l1 + l2) := by
  have hsq := sq_nonneg (l1 - l2)
  rw [sq_sub_eq] at hsq
  have hadd : (l1 + l2) * (l1 + l2) = l1 * l1 + 2 * (l1 * l2) + l2 * l2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm l2 l1]; omega
  omega
