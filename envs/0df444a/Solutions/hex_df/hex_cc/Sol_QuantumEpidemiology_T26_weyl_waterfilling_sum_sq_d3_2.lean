-- Prove2me | solution 2 for QuantumEpidemiology.T26_weyl_waterfilling_sum_sq_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:27:12.74636+00:00
-- url     : https://prove2.me/submissions/12e61bdd-0857-40a4-be6f-a1c8bb0245a2

import Theorems.hex_72.hex_12.Thm_QuantumEpidemiology_mul_nonneg_int

open QuantumEpidemiology

theorem solution (a1 a2 a3 u1 u2 u3 : Int)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (b1 : a1 ≤ u1) (b2 : a2 ≤ u2) (b3 : a3 ≤ u3) :
    a1 * a1 + a2 * a2 + a3 * a3 ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
  have s1 : a1 * a1 ≤ u1 * u1 := by
    have hd : u1 * u1 - a1 * a1 = (u1 - a1) * (u1 + a1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u1 a1]; omega
    have hnn := mul_nonneg_int (by omega : 0 ≤ u1 - a1) (by omega : 0 ≤ u1 + a1); omega
  have s2 : a2 * a2 ≤ u2 * u2 := by
    have hd : u2 * u2 - a2 * a2 = (u2 - a2) * (u2 + a2) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 a2]; omega
    have hnn := mul_nonneg_int (by omega : 0 ≤ u2 - a2) (by omega : 0 ≤ u2 + a2); omega
  have s3 : a3 * a3 ≤ u3 * u3 := by
    have hd : u3 * u3 - a3 * a3 = (u3 - a3) * (u3 + a3) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u3 a3]; omega
    have hnn := mul_nonneg_int (by omega : 0 ≤ u3 - a3) (by omega : 0 ≤ u3 + a3); omega
  omega
