-- Prove2me | solution 1 for QuantumThermomajorization.correlated_thermal_corner_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:30:47.740182+00:00
-- url     : https://prove2.me/submissions/49b1aed5-7248-4c9b-b787-1dbc7ecab5f1

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (gi cj rpn rpd rqn rqd : Int)
    (hgi : 0 < gi) (hcj : 0 < cj)
    (hlt : rpn * rqd < rqn * rpd) :
    gi * cj * (rqn * rpd - rpn * rqd) > 0 ∧
    gi * (rqn * rpd) * cj - gi * (rpn * rqd) * cj = gi * cj * (rqn * rpd - rpn * rqd) := by
  have h1 : 0 < gi * cj := mul_pos_int hgi hcj
  have h2 : 0 < gi * cj * (rqn * rpd - rpn * rqd) := mul_pos_int h1 (by omega)
  exact ⟨h2, by grind⟩
