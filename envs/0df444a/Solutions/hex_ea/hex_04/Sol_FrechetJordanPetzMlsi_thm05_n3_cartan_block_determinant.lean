-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm05_n3_cartan_block_determinant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:37:14.883041+00:00
-- url     : https://prove2.me/submissions/04e858f6-5930-4906-ab4e-d35d12be74c0

import Theorems.hex_b8.hex_67.Thm_FrechetJordanPetzMlsi_int_sq_nonneg

open FrechetJordanPetzMlsi

theorem solution (p q : Int) (hq : q > 0) (hbound : 3 * p <= q) (hneg : -q <= 3 * p) :
    4 * q * q - 3 * p * p > 0 /\
    (4 * q) * (4 * q) - 4 * (4 * q * q - 3 * p * p) = 12 * p * p := by
  have h9p2 : 9 * (p * p) <= q * q := by
    by_cases hp : p >= 0
    · have h1 : 3 * p >= 0 := by omega
      have hm := Int.mul_le_mul hbound hbound h1 (by omega)
      have heq : (3 * p) * (3 * p) = 9 * (p * p) := by grind
      omega
    · have h1 : -3 * p >= 0 := by omega
      have h2 : -3 * p <= q := by omega
      have hm := Int.mul_le_mul h2 h2 h1 (by omega)
      have heq : (-3 * p) * (-3 * p) = 9 * (p * p) := by grind
      omega
  have hq2 : q * q > 0 := Int.mul_pos hq hq
  have hp2 : p * p >= 0 := int_sq_nonneg p
  have hassoc1 : 4 * q * q = 4 * (q * q) := by grind
  have hassoc2 : 3 * p * p = 3 * (p * p) := by grind
  refine ⟨by omega, by grind⟩
