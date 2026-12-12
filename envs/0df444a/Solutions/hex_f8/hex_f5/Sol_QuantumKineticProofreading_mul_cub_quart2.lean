-- Prove2me | solution 1 for QuantumKineticProofreading.mul_cub_quart2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:35:34.922121+00:00
-- url     : https://prove2.me/submissions/22c62e51-abf4-4979-a328-ba6b820bae34

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (a0 a1 a2 a3 b0 b1 b2 b3 b4 p q : Int) :
    (a0 * (p * p * p) + a1 * (p * p * q) + a2 * (p * q * q) + a3 * (q * q * q)) *
    (b0 * (p * p * p * p) + b1 * (p * p * p * q) + b2 * (p * p * q * q) + b3 * (p * q * q * q) + b4 * (q * q * q * q)) =
    (a0 * b0) * (p * p * p * p * p * p * p) +
    (a0 * b1 + a1 * b0) * (p * p * p * p * p * p * q) +
    (a0 * b2 + a1 * b1 + a2 * b0) * (p * p * p * p * p * q * q) +
    (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * (p * p * p * p * q * q * q) +
    (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) * (p * p * p * q * q * q * q) +
    (a1 * b4 + a2 * b3 + a3 * b2) * (p * p * q * q * q * q * q) +
    (a2 * b4 + a3 * b3) * (p * q * q * q * q * q * q) +
    (a3 * b4) * (q * q * q * q * q * q * q) := by
  have t00 : (a0 * (p * p * p)) * (b0 * (p * p * p * p)) = (a0 * b0) * (p * p * p * p * p * p * p) := by ac_rfl
  have t01 : (a0 * (p * p * p)) * (b1 * (p * p * p * q)) = (a0 * b1) * (p * p * p * p * p * p * q) := by ac_rfl
  have t02 : (a0 * (p * p * p)) * (b2 * (p * p * q * q)) = (a0 * b2) * (p * p * p * p * p * q * q) := by ac_rfl
  have t03 : (a0 * (p * p * p)) * (b3 * (p * q * q * q)) = (a0 * b3) * (p * p * p * p * q * q * q) := by ac_rfl
  have t04 : (a0 * (p * p * p)) * (b4 * (q * q * q * q)) = (a0 * b4) * (p * p * p * q * q * q * q) := by ac_rfl
  have t10 : (a1 * (p * p * q)) * (b0 * (p * p * p * p)) = (a1 * b0) * (p * p * p * p * p * p * q) := by ac_rfl
  have t11 : (a1 * (p * p * q)) * (b1 * (p * p * p * q)) = (a1 * b1) * (p * p * p * p * p * q * q) := by ac_rfl
  have t12 : (a1 * (p * p * q)) * (b2 * (p * p * q * q)) = (a1 * b2) * (p * p * p * p * q * q * q) := by ac_rfl
  have t13 : (a1 * (p * p * q)) * (b3 * (p * q * q * q)) = (a1 * b3) * (p * p * p * q * q * q * q) := by ac_rfl
  have t14 : (a1 * (p * p * q)) * (b4 * (q * q * q * q)) = (a1 * b4) * (p * p * q * q * q * q * q) := by ac_rfl
  have t20 : (a2 * (p * q * q)) * (b0 * (p * p * p * p)) = (a2 * b0) * (p * p * p * p * p * q * q) := by ac_rfl
  have t21 : (a2 * (p * q * q)) * (b1 * (p * p * p * q)) = (a2 * b1) * (p * p * p * p * q * q * q) := by ac_rfl
  have t22 : (a2 * (p * q * q)) * (b2 * (p * p * q * q)) = (a2 * b2) * (p * p * p * q * q * q * q) := by ac_rfl
  have t23 : (a2 * (p * q * q)) * (b3 * (p * q * q * q)) = (a2 * b3) * (p * p * q * q * q * q * q) := by ac_rfl
  have t24 : (a2 * (p * q * q)) * (b4 * (q * q * q * q)) = (a2 * b4) * (p * q * q * q * q * q * q) := by ac_rfl
  have t30 : (a3 * (q * q * q)) * (b0 * (p * p * p * p)) = (a3 * b0) * (p * p * p * p * q * q * q) := by ac_rfl
  have t31 : (a3 * (q * q * q)) * (b1 * (p * p * p * q)) = (a3 * b1) * (p * p * p * q * q * q * q) := by ac_rfl
  have t32 : (a3 * (q * q * q)) * (b2 * (p * p * q * q)) = (a3 * b2) * (p * p * q * q * q * q * q) := by ac_rfl
  have t33 : (a3 * (q * q * q)) * (b3 * (p * q * q * q)) = (a3 * b3) * (p * q * q * q * q * q * q) := by ac_rfl
  have t34 : (a3 * (q * q * q)) * (b4 * (q * q * q * q)) = (a3 * b4) * (q * q * q * q * q * q * q) := by ac_rfl
  simp only [Int.add_mul, Int.mul_add, t00, t01, t02, t03, t04, t10, t11, t12, t13, t14,
             t20, t21, t22, t23, t24, t30, t31, t32, t33, t34]
  omega
