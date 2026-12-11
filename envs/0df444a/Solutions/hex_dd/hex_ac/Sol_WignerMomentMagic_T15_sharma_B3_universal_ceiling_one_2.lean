-- Prove2me | solution 2 for WignerMomentMagic.T15_sharma_B3_universal_ceiling_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:44:58.848087+00:00
-- url     : https://prove2.me/submissions/b54c52d4-3569-4d2b-9b2f-5b13fd3c338d

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (P b : Int) (hP0 : 0 ≤ P) (hb : -P ≤ b) :
    P * P - b ≤ P * (1 + 2 * P + b) := by
  have h1 : 0 ≤ (P + 1) * (b + P) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.one_mul] at h1
  rw [Int.mul_add, Int.mul_add, Int.mul_one]
  have h2 : P * (2 * P) = 2 * (P * P) := by rw [← Int.mul_assoc, Int.mul_comm P 2, Int.mul_assoc]
  rw [h2]
  omega
