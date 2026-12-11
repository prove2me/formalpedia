-- Prove2me | solution 1 for QuantumCRNT.T12_clock_cubic_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:36:48.557905+00:00
-- url     : https://prove2.me/submissions/3bbdee06-ea8f-4c25-b159-9ab5fe70ef60

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (v1 v2 : Int) (h1 : 1 ≤ v1) (h2 : v1 < v2) :
    (v1 * v1 * v1 + v1 * v1 - v1 - 9) < (v2 * v2 * v2 + v2 * v2 - v2 - 9) := by
  have hd : 0 < v2 - v1 := by omega
  have hf : 0 < v2 * v2 + v2 * v1 + v1 * v1 + v2 + v1 - 1 := by
    have p1 : 1 ≤ v1 * v1 := Int.mul_pos (by omega) (by omega)
    have p2 : 1 ≤ v2 * v2 := Int.mul_pos (by omega) (by omega)
    have p3 : 1 ≤ v2 * v1 := Int.mul_pos (by omega) (by omega)
    omega
  have hprod : 0 < (v2 - v1) * (v2 * v2 + v2 * v1 + v1 * v1 + v2 + v1 - 1) :=
    mul_pos_int hd hf
  have hid :
      (v2 - v1) * (v2 * v2 + v2 * v1 + v1 * v1 + v2 + v1 - 1) =
      (v2 * v2 * v2 + v2 * v2 - v2 - 9) - (v1 * v1 * v1 + v1 * v1 - v1 - 9) := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]
    have a1 : v2 * (v2 * v2) = v2 * v2 * v2 := by ac_rfl
    have a2 : v1 * (v1 * v1) = v1 * v1 * v1 := by ac_rfl
    have a3 : v2 * (v2 * v1) = v1 * (v2 * v2) := by ac_rfl
    have a4 : v2 * (v1 * v1) = v1 * (v2 * v1) := by ac_rfl
    have a5 : v1 * v2 = v2 * v1 := by ac_rfl
    rw [a1, a2, a3, a4, a5]
    omega
  omega
