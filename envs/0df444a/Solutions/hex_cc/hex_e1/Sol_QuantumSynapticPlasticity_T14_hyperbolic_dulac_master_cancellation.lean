-- Prove2me | solution 1 for QuantumSynapticPlasticity.T14_hyperbolic_dulac_master_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:49:36.503402+00:00
-- url     : https://prove2.me/submissions/cafca261-7802-4879-a490-1f579ffbc0d1

import Theorems.hex_94.hex_a5.Thm_QuantumSynapticPlasticity_mul_const_prod

open QuantumSynapticPlasticity

theorem solution (a gp y z D : Int) :
    2 * D * ((-3) * a * z - gp) - 3 * ((-2) * a * z * D + 2 * gp * (y * y)) =
      (-2) * gp * (D + 3 * (y * y)) := by
  simp only [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have h1 : 2 * D * (3 * a * z) = 6 * (a * z * D) := by
    rw [Int.mul_assoc 3 a z, mul_const_prod 2 3 D (a * z), Int.mul_comm D (a * z)]
    rfl
  have h2 : 3 * (2 * a * z * D) = 6 * (a * z * D) := by
    rw [Int.mul_assoc 2 a z, Int.mul_assoc 2 (a * z) D, ← Int.mul_assoc 3 2 (a * z * D)]
    rfl
  have h3 : 2 * D * gp = 2 * gp * D := by rw [Int.mul_assoc, Int.mul_comm D gp, ← Int.mul_assoc]
  have h4 : 3 * (2 * gp * (y * y)) = 6 * (gp * (y * y)) := by
    rw [Int.mul_assoc 2 gp (y * y), ← Int.mul_assoc 3 2 (gp * (y * y))]
    rfl
  have h5 : 2 * gp * (3 * (y * y)) = 6 * (gp * (y * y)) := by
    rw [mul_const_prod 2 3 gp (y * y)]
    rfl
  rw [h1, h2, h3, h4, h5]
  omega
