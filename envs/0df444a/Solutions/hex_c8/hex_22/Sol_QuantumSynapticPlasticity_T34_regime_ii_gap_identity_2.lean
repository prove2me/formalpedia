-- Prove2me | solution 2 for QuantumSynapticPlasticity.T34_regime_ii_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:21:27.647881+00:00
-- url     : https://prove2.me/submissions/641b2c07-bc68-4c8a-824d-28d0524ecd55

import Theorems.hex_94.hex_a5.Thm_QuantumSynapticPlasticity_mul_const_prod

open QuantumSynapticPlasticity

theorem solution (a2 u2 : Int) :
    (4 * (a2 * a2) + 4 * (u2 * a2)) - (8 * (u2 * a2) - u2 * u2) =
      (2 * a2 - u2) * (2 * a2 - u2) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : (2 * a2) * (2 * a2) = 4 * (a2 * a2) := mul_const_prod 2 2 a2 a2
  have h2 : (2 * a2) * u2 = 2 * (u2 * a2) := by rw [Int.mul_assoc, Int.mul_comm a2 u2]
  have h3 : u2 * (2 * a2) = 2 * (u2 * a2) := by rw [Int.mul_left_comm u2 2 a2]
  rw [h1, h2, h3]
  omega
