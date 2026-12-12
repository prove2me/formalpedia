-- Prove2me | solution 1 for QuantumKineticProofreading.mul_quad_quad2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:35:18.420289+00:00
-- url     : https://prove2.me/submissions/325ae976-d55c-41aa-8913-776e959031a2

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (a b c d e f p q : Int) :
    (a * (p * p) + b * (p * q) + c * (q * q)) * (d * (p * p) + e * (p * q) + f * (q * q)) =
    (a * d) * (p * p * p * p) + (a * e + b * d) * (p * p * p * q) +
    (a * f + b * e + c * d) * (p * p * q * q) + (b * f + c * e) * (p * q * q * q) +
    (c * f) * (q * q * q * q) := by
  have h1 : (a * (p * p)) * (d * (p * p)) = (a * d) * (p * p * p * p) := by ac_rfl
  have h2 : (a * (p * p)) * (e * (p * q)) = (a * e) * (p * p * p * q) := by ac_rfl
  have h3 : (a * (p * p)) * (f * (q * q)) = (a * f) * (p * p * q * q) := by ac_rfl
  have h4 : (b * (p * q)) * (d * (p * p)) = (b * d) * (p * p * p * q) := by ac_rfl
  have h5 : (b * (p * q)) * (e * (p * q)) = (b * e) * (p * p * q * q) := by ac_rfl
  have h6 : (b * (p * q)) * (f * (q * q)) = (b * f) * (p * q * q * q) := by ac_rfl
  have h7 : (c * (q * q)) * (d * (p * p)) = (c * d) * (p * p * q * q) := by ac_rfl
  have h8 : (c * (q * q)) * (e * (p * q)) = (c * e) * (p * q * q * q) := by ac_rfl
  have h9 : (c * (q * q)) * (f * (q * q)) = (c * f) * (q * q * q * q) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  omega
