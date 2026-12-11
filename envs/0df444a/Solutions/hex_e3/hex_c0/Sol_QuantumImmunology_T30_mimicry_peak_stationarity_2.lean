-- Prove2me | solution 2 for QuantumImmunology.T30_mimicry_peak_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:59:18.130366+00:00
-- url     : https://prove2.me/submissions/ebf1dfc6-40ab-4d37-80b2-57f7e495b2bb

import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (r x S : Int) :
    -- Scaled by S: (S - r)^2 + 4*r*(S - x) - S*(S + r - 2*r*x/S) -> scaled by S^2:
    -- (S - r)^2 + 4*r*(S - x) = S*(S + r) - 2*r*x iff 2*r*x = r*(S + r)!
    ((S - r) * (S - r) + 4 * (r * (S - x)) = S * (S + r) - 2 * (r * x)) ↔ (2 * (r * x) = r * (S + r)) := by
  rw [sq_sub_eq, Int.mul_sub, Int.mul_add, Int.mul_add]
  have h1 : r * S = S * r := Int.mul_comm r S
  rw [h1]
  constructor <;> intro h <;> omega
