-- Prove2me | solution 1 for GaussianSymplecticCore.entanglement_energy_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:35:30.76308+00:00
-- url     : https://prove2.me/submissions/ee56a002-0389-453d-b768-95a7f2537815

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP
import Theorems.hex_01.hex_8e.Thm_GaussianSymplecticCore_sq_nonneg

open GaussianSymplecticCore

theorem solution (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    (0 < 8 * (p * q)) ∧
    ((q - 2 * p) * (q - 2 * p) = q * q - 4 * (p * q) + 4 * (p * p)) ∧
    (0 ≤ (q - 2 * p) * (q - 2 * p)) ∧
    ((q - 2 * p) * (q - 2 * p) = 0 ↔ q = 2 * p) := by
  have hpq_pos : 0 < p * q := Int.mul_pos hp hq
  have hexp : (q - 2 * p) * (q - 2 * p) = q * q - 4 * (p * q) + 4 * (p * p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (2 * p) q]
    have h1 : q * (2 * p) = 2 * (p * q) := by
      calc q * (2 * p) = (2 * p) * q := Int.mul_comm q (2 * p)
        _ = 2 * (p * q) := Int.mul_assoc 2 p q
    have h2 : (2 * p) * (2 * p) = 4 * (p * p) := by
      calc (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (p * p)) := by rw [← Int.mul_assoc p 2 p, Int.mul_comm p 2, Int.mul_assoc]
        _ = 4 * (p * p) := by rw [← Int.mul_assoc]; rfl
    rw [h1, h2]; omega
  refine ⟨by omega, hexp, sq_nonneg _, ?_⟩
  constructor
  · intro hz
    by_cases h0 : q - 2 * p = 0
    · omega
    · by_cases hpos : 0 < q - 2 * p
      · have := Int.mul_pos hpos hpos; omega
      · have hneg : 0 < -(q - 2 * p) := by omega
        have h := Int.mul_pos hneg hneg
        rw [Int.neg_mul_neg] at h; omega
  · intro hqeq
    have : q - 2 * p = 0 := by omega
    rw [this]; rfl
