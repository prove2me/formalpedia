-- Prove2me | solution 1 for QuantumEpigenetics.T06_unimodal_purity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:00:12.610926+00:00
-- url     : https://prove2.me/submissions/ac90edd9-689d-4ff1-abea-d99f85e5f31f

import Theorems.hex_69.hex_03.Thm_QuantumEpigenetics_sq_sub_eq

open QuantumEpigenetics

theorem solution (d p q S : Int) (hsum : p + (d - 1) * q = S) :
    (d - 1) * (p * p + (d - 1) * (q * q)) = d * (p * p) - 2 * (S * p) + S * S := by
  have hq : (d - 1) * q = S - p := by omega
  have hsq : ((d - 1) * q) * ((d - 1) * q) = (S - p) * (S - p) := by rw [hq]
  have hmul : (d - 1) * ((d - 1) * (q * q)) = ((d - 1) * q) * ((d - 1) * q) := by
    have c1 : (d - 1) * (q * q) = ((d - 1) * q) * q := (Int.mul_assoc (d - 1) q q).symm
    have c2 : (d - 1) * (((d - 1) * q) * q) = ((d - 1) * q) * ((d - 1) * q) := by
      rw [← Int.mul_assoc, Int.mul_comm (d - 1) ((d - 1) * q), Int.mul_assoc]
    rw [c1, c2]
  rw [Int.mul_add, hmul, hsq, sq_sub_eq, Int.sub_mul, Int.one_mul]
  omega
