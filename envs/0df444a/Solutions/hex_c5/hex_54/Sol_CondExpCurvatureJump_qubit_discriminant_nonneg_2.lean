-- Prove2me | solution 2 for CondExpCurvatureJump.qubit_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:31:41.955754+00:00
-- url     : https://prove2.me/submissions/8b014322-f5ee-4869-863a-10b1b33263b8

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (p q u v : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (_hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (p - q) * (p - q) ≤ (p + q) * (p + q) - 4 * p * q * u := by
  have hident :
      (p + q) * (p + q) - 4 * p * q * u - (p - q) * (p - q) = 4 * p * q * v := by
    grind
  have hnonneg : 0 ≤ 4 * p * q * v :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hq) hv
  omega
