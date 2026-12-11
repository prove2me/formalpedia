-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_all_d_cubic_sharp_bound_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:44:13.167693+00:00
-- url     : https://prove2.me/submissions/25660d4d-8527-47a8-b91b-645377c8ec0e

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (d s : Int) (hd : 3 ≤ d) (hs : 1 ≤ s) :
    0 ≤ s * s * s + (d - 2) * (s * s) - (d - 1) * s := by
  have hid : s * s * s + (d - 2) * (s * s) - (d - 1) * s = s * (s - 1) * (s + d - 1) := by
    have h1 : (s - 1) * (s + d - 1) = s * s + (d - 2) * s - (d - 1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.sub_mul, Int.mul_one]
      have a1 : s * d = d * s := Int.mul_comm s d
      rw [a1]; omega
    rw [Int.mul_assoc s (s - 1) (s + d - 1), h1, Int.mul_sub, Int.mul_add]
    have a2 : s * (s * s) = s * s * s := (Int.mul_assoc s s s).symm
    have a3 : s * ((d - 2) * s) = (d - 2) * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s (d - 2), Int.mul_assoc]
    have a4 : s * (d - 1) = (d - 1) * s := Int.mul_comm s (d - 1)
    rw [a2, a3, a4]
  rw [hid]
  exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
