-- Prove2me | solution 1 for QuantumEpigenetics.T07_unimodal_autocatalytic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:00:29.381387+00:00
-- url     : https://prove2.me/submissions/5d0c7882-d08a-437f-86f7-93e698bf372e

import Theorems.hex_f0.hex_70.Thm_QuantumEpigenetics_T06_unimodal_purity_identity

open QuantumEpigenetics

theorem solution (d p q S : Int) (hsum : p + (d - 1) * q = S) :
    (d - 1) * (p * S - (p * p + (d - 1) * (q * q))) = (S - p) * (d * p - S) := by
  have hpur := T06_unimodal_purity_identity d p q S hsum
  rw [Int.mul_sub, hpur, Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : S * (d * p) = d * (p * S) := by
    rw [← Int.mul_assoc, Int.mul_comm S d, Int.mul_assoc, Int.mul_comm S p]
  have h2 : p * (d * p) = d * (p * p) := by
    rw [← Int.mul_assoc, Int.mul_comm p d, Int.mul_assoc]
  have h3 : S * p = p * S := Int.mul_comm S p
  rw [h1, h2, h3]
  omega
