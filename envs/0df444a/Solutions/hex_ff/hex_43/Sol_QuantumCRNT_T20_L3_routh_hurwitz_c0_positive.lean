-- Prove2me | solution 1 for QuantumCRNT.T20_L3_routh_hurwitz_c0_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:38:47.025506+00:00
-- url     : https://prove2.me/submissions/5bc9c953-c5d6-4277-9375-9e3ba1bdda42

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (p q : Int) (hq : 0 < q) (h : 31 * q ≤ 100 * p) :
    0 < p * p + 3 * p * q - q * q := by
  -- Multiply by 10000: (100*p)^2 + 300*(100*p)*q - 10000*q^2 >= (961 + 9300 - 10000)*q^2 = 261*q^2 > 0!
  have hq2 : 0 < q * q := mul_pos_int hq hq
  have hp_pos : 0 < 100 * p := by omega
  have h1 : 31 * 31 * (q * q) ≤ (100 * p) * (100 * p) := by
    have hsq := Int.mul_le_mul h h (by omega) (by omega)
    have lhs_eq : 31 * q * (31 * q) = 31 * 31 * (q * q) := by ac_rfl
    rw [← lhs_eq]; exact hsq
  have h2 : 31 * (q * q) ≤ (100 * p) * q := by
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ q)
    have lhs_eq : 31 * q * q = 31 * (q * q) := by ac_rfl
    rw [← lhs_eq]; exact hm
  have hscale : 10000 * (p * p + 3 * p * q - q * q) =
      (100 * p) * (100 * p) + 300 * ((100 * p) * q) - 10000 * (q * q) := by
    simp only [Int.mul_add, Int.mul_sub]
    have a1 : 10000 * (p * p) = 100 * p * (100 * p) := by ac_rfl
    have a2 : 10000 * (3 * p * q) = 300 * (100 * p * q) := by ac_rfl
    rw [a1, a2]
  have hbig : 0 < 10000 * (p * p + 3 * p * q - q * q) := by omega
  omega
