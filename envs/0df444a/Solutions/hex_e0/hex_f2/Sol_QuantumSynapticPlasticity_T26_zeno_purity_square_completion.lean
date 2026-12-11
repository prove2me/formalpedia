-- Prove2me | solution 1 for QuantumSynapticPlasticity.T26_zeno_purity_square_completion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:52:52.791285+00:00
-- url     : https://prove2.me/submissions/85a22581-e75e-4787-ab2d-6761ed69e75a

import Theorems.hex_94.hex_a5.Thm_QuantumSynapticPlasticity_mul_const_prod
import Theorems.hex_ca.hex_6a.Thm_QuantumSynapticPlasticity_sq_sub

open QuantumSynapticPlasticity

theorem solution (a2 u2 q D : Int) :
    4 * a2 * (q * D * u2 + a2 * ((D - q) * (D - q))) =
      u2 * (D * D) * (4 * a2 - u2) + (2 * a2 * (D - q) - u2 * D) * (2 * a2 * (D - q) - u2 * D) := by
  have hL : 4 * a2 * (q * D * u2 + a2 * ((D - q) * (D - q))) =
      4 * (a2 * (u2 * (q * D))) + 4 * (a2 * a2 * ((D - q) * (D - q))) := by
    rw [Int.mul_add, Int.mul_assoc 4 a2 (q * D * u2), Int.mul_comm (q * D) u2,
        Int.mul_assoc 4 a2 (a2 * ((D - q) * (D - q))), ← Int.mul_assoc a2 a2 ((D - q) * (D - q))]
  have hsq : (2 * a2 * (D - q) - u2 * D) * (2 * a2 * (D - q) - u2 * D) =
      4 * (a2 * a2 * ((D - q) * (D - q))) - 4 * (a2 * (u2 * (D * D))) + 4 * (a2 * (u2 * (q * D))) + u2 * (D * D) * u2 := by
    rw [sq_sub (2 * a2 * (D - q)) (u2 * D)]
    have p1 : (2 * a2 * (D - q)) * (2 * a2 * (D - q)) = 4 * (a2 * a2 * ((D - q) * (D - q))) := by
      rw [Int.mul_assoc 2 a2 (D - q), mul_const_prod 2 2 (a2 * (D - q)) (a2 * (D - q)),
          mul_const_prod a2 a2 (D - q) (D - q)]
      rfl
    have p2 : (2 * a2 * (D - q)) * (u2 * D) = 2 * (a2 * (u2 * (D * D))) - 2 * (a2 * (u2 * (q * D))) := by
      rw [Int.mul_assoc 2 a2 (D - q), Int.mul_assoc 2 (a2 * (D - q)) (u2 * D),
          Int.mul_sub a2 D q, Int.sub_mul (a2 * D) (a2 * q) (u2 * D), Int.mul_sub]
      have t1 : (a2 * D) * (u2 * D) = a2 * (u2 * (D * D)) := by rw [mul_const_prod a2 u2 D D, Int.mul_assoc]
      have t2 : (a2 * q) * (u2 * D) = a2 * (u2 * (q * D)) := by rw [mul_const_prod a2 u2 q D, Int.mul_assoc]
      rw [t1, t2]
    have p4 : (u2 * D) * (u2 * D) = u2 * (D * D) * u2 := by
      rw [mul_const_prod u2 u2 D D, Int.mul_assoc u2 u2 (D * D), Int.mul_comm u2 (D * D), ← Int.mul_assoc u2 (D * D) u2]
      rw [Int.mul_comm (D * D) u2, Int.mul_assoc u2 (D * D) u2]
    rw [p1, p2, p4, Int.mul_sub]
    omega
  have hR1 : u2 * (D * D) * (4 * a2 - u2) = 4 * (a2 * (u2 * (D * D))) - u2 * (D * D) * u2 := by
    rw [Int.mul_sub]
    have m : u2 * (D * D) * (4 * a2) = 4 * (a2 * (u2 * (D * D))) := by
      rw [Int.mul_comm (u2 * (D * D)) (4 * a2), Int.mul_assoc 4 a2 (u2 * (D * D))]
    rw [m]
  rw [hL, hR1, hsq]
  omega
