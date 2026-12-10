-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p2_r2_amgm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:02:13.532427+00:00
-- url     : https://prove2.me/submissions/f5d28711-a424-4a6a-9431-8e2b0d75858d

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D
import Theorems.hex_96.hex_3c.Thm_GaussianEllipticWickTuran_am_gm_int
import Theorems.hex_84.hex_f5.Thm_GaussianEllipticWickTuran_int_mul4
import Theorems.hex_e1.hex_11.Thm_GaussianEllipticWickTuran_int_pow2_eq

open GaussianEllipticWickTuran

theorem solution (zn zd : Int) (hzn : 0 < zn) (hzd : 0 < zd) :
    192 * (zn * zd) ^ 2 ≤ (6 * zd * zd + 8 * zn * zn) ^ 2 := by
  rw [int_pow2_eq (zn * zd), int_pow2_eq (6 * zd * zd + 8 * zn * zn)]
  have h1 := am_gm_int (6 * zd * zd) (8 * zn * zn)
  have h2 : 4 * ((6 * zd * zd) * (8 * zn * zn)) = 192 * ((zn * zd) * (zn * zd)) := by
    have a : (6 * zd * zd) * (8 * zn * zn) = 48 * ((zd * zd) * (zn * zn)) := by
      rw [Int.mul_assoc 6 zd zd, Int.mul_assoc 8 zn zn, int_mul4 6 (zd * zd) 8 (zn * zn)]
      rfl
    have b : (zd * zd) * (zn * zn) = (zn * zd) * (zn * zd) := by
      rw [int_mul4 zd zd zn zn, Int.mul_comm zd zn]
    rw [a, b, ← Int.mul_assoc]; rfl
  have _ := Int.mul_pos hzn hzd
  omega
