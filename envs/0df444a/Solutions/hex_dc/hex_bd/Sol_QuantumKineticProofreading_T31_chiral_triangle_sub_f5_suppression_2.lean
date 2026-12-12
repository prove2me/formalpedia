-- Prove2me | solution 2 for QuantumKineticProofreading.T31_chiral_triangle_sub_f5_suppression
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:18:17.179145+00:00
-- url     : https://prove2.me/submissions/058f771e-022b-4931-a3d4-ea243e3bfd48

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_20.hex_d8.Thm_QuantumKineticProofreading_int_sq_pos
import Theorems.hex_7c.hex_d3.Thm_QuantumKineticProofreading_mul_lin2

open QuantumKineticProofreading

theorem solution (p q : Int) (hq : p < q) :
    q * q < 3 * (p * p) - 6 * (p * q) + 4 * (q * q) := by
  have hid : 3 * (p * p) - 6 * (p * q) + 4 * (q * q) - q * q = 3 * ((q - p) * (q - p)) := by
    have hsq : (q - p) * (q - p) = 1 * (p * p) + (-2) * (p * q) + 1 * (q * q) := by
      have e : q - p = (-1) * p + 1 * q := by omega
      rw [e, mul_lin2]; rfl
    rw [hsq, Int.mul_add, Int.mul_add]
    have h32 : 3 * ((-2) * (p * q)) = (-6) * (p * q) := by rw [← Int.mul_assoc]; rfl
    rw [h32]
    simp only [Int.one_mul]
    omega
  have hqp : q - p ≠ 0 := by omega
  have hsq : 0 < (q - p) * (q - p) := int_sq_pos hqp
  omega
