-- Prove2me | solution 1 for QuantumMolecularMotors.T07_classical_linear_emp_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:14:23.94921+00:00
-- url     : https://prove2.me/submissions/39f32903-7ec6-43d3-a2dc-33656be7892e

import Theorems.hex_27.hex_80.Thm_QuantumMolecularMotors_mul_sub_sq
import Theorems.hex_9f.hex_2a.Thm_QuantumMolecularMotors_sq_nonneg

open QuantumMolecularMotors

theorem solution (e m : Int) :
    4 * e * (m - e) ≤ m * m := by
  have hsq : 0 ≤ (m - 2 * e) * (m - 2 * e) := sq_nonneg (m - 2 * e)
  rw [mul_sub_sq m (2 * e)] at hsq
  have h1 : (2 * e) * (2 * e) = 4 * (e * e) := by
    rw [Int.mul_assoc, Int.mul_left_comm e 2 e, ← Int.mul_assoc]; rfl
  have h2 : 2 * m * (2 * e) = 4 * (e * m) := by
    rw [Int.mul_assoc 2 m (2 * e), Int.mul_left_comm m 2 e, ← Int.mul_assoc 2 2 (m * e), Int.mul_comm m e]; rfl
  have h3 : 4 * e * (m - e) = 4 * (e * m) - 4 * (e * e) := by
    rw [Int.mul_sub, Int.mul_assoc 4 e m, Int.mul_assoc 4 e e]
  omega
