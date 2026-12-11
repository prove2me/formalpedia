-- Prove2me | solution 1 for QuantumMorphogenesis.T23_finite_eta_dephasing_strictly_below_gpmax
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:23:27.418151+00:00
-- url     : https://prove2.me/submissions/045e4a91-affa-4ccd-9071-b566a015452b

import Theorems.hex_81.hex_d3.Thm_QuantumMorphogenesis_T18_max_growth_below_reactivity_abscissa
import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int

open QuantumMorphogenesis

theorem solution (S B eta s : Int)
    (hS : 0 ≤ S) (hB : S < B) (heta : 0 < eta) (hs : s * s = 1 + eta * eta) :
    (S * s) * (S * s) < (S * eta + B) * (S * eta + B) := by
  have hSB : S * S < B * B := T18_max_growth_below_reactivity_abscissa S B hS hB
  have hpos : 0 ≤ S * eta * B := mul_nonneg_int (mul_nonneg_int hS (by omega)) (by omega)
  have hL : (S * s) * (S * s) = S * S + (S * eta) * (S * eta) := by
    have a1 : (S * s) * (S * s) = (S * S) * (s * s) := by ac_rfl
    rw [a1, hs, Int.mul_add, Int.mul_one]
    have a2 : S * S * (eta * eta) = (S * eta) * (S * eta) := by ac_rfl
    rw [a2]
  have hR : (S * eta + B) * (S * eta + B) = (S * eta) * (S * eta) + 2 * (S * eta * B) + B * B := by
    simp only [Int.add_mul, Int.mul_add]
    have a1 : B * (S * eta) = S * eta * B := by ac_rfl
    rw [a1]
    omega
  rw [hL, hR]
  omega
