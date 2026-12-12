-- Prove2me | solution 1 for SandpileSharpHessianExt.int_abs_le_two_of_sq_le_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:16:10.60607+00:00
-- url     : https://prove2.me/submissions/6763dd56-9cee-4184-8d5e-4341847401fc

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {a : Int} (h : a * a ≤ 4) : -2 ≤ a ∧ a ≤ 2 := by
  constructor
  · by_cases hlt : a ≤ -3
    · have hge : 3 ≤ -a := by omega
      have hsq : 9 ≤ (-a) * (-a) := Int.mul_le_mul hge hge (by omega) (by omega)
      rw [Int.neg_mul_neg] at hsq
      omega
    · omega
  · by_cases hgt : 3 ≤ a
    · have hsq : 9 ≤ a * a := Int.mul_le_mul hgt hgt (by omega) (by omega)
      omega
    · omega
