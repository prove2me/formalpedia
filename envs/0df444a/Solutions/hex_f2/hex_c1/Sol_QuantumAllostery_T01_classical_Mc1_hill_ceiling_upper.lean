-- Prove2me | solution 1 for QuantumAllostery.T01_classical_Mc1_hill_ceiling_upper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:13:18.853556+00:00
-- url     : https://prove2.me/submissions/5afe8832-986f-4afe-b87e-d925ea063eab

import Theorems.hex_e7.hex_cc.Thm_QuantumAllostery_mul_nonneg_int

open QuantumAllostery

theorem solution (a0 a1 d0 d1 c : Int)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hc : 0 ≤ c) :
    c * (a1 * d0 - a0 * d1) ≤ (a0 + a1 * c) * (d0 + d1 * c) := by
  have p1 : 0 ≤ a0 * d0 := mul_nonneg_int ha0 hd0
  have p2 : 0 ≤ (a0 * d1) * c := mul_nonneg_int (mul_nonneg_int ha0 hd1) hc
  have p3 : 0 ≤ (a1 * d1) * (c * c) := mul_nonneg_int (mul_nonneg_int ha1 hd1) (mul_nonneg_int hc hc)
  have hexp : (a0 + a1 * c) * (d0 + d1 * c) - c * (a1 * d0 - a0 * d1) =
      a0 * d0 + 2 * ((a0 * d1) * c) + (a1 * d1) * (c * c) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have h1 : a0 * (d1 * c) = (a0 * d1) * c := by ac_rfl
    have h2 : a1 * c * d0 = c * (a1 * d0) := by ac_rfl
    have h3 : a1 * c * (d1 * c) = (a1 * d1) * (c * c) := by ac_rfl
    have h4 : c * (a0 * d1) = (a0 * d1) * c := by ac_rfl
    rw [h1, h2, h3, h4]
    omega
  omega
