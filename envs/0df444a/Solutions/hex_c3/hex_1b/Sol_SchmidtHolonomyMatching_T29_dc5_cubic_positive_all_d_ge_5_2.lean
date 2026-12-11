-- Prove2me | solution 2 for SchmidtHolonomyMatching.T29_dc5_cubic_positive_all_d_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:39:08.074772+00:00
-- url     : https://prove2.me/submissions/7f021b34-63f4-48cb-bde5-bfad958c612b

import Theorems.hex_ad.hex_99.Thm_SchmidtHolonomyMatching_mul_nonneg_three

open SchmidtHolonomyMatching

theorem solution (d : Int) (hd : 5 ≤ d) :
    0 < d * d * d - 7 * (d * d) + 11 * d - 4 := by
  have hk : 0 ≤ d - 5 := by omega
  have hfact :
      d * d * d - 7 * (d * d) + 11 * d - 4
      = (d - 5) * (d - 5) * (d - 5) + 8 * ((d - 5) * (d - 5)) + 16 * (d - 5) + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : d * 5 = 5 * d := Int.mul_comm d 5
    have c2 : d * (5 * d) = 5 * (d * d) := Int.mul_left_comm d 5 d
    rw [c1, c2]
    omega
  rw [hfact]
  have h1 : 0 ≤ (d - 5) * (d - 5) * (d - 5) := mul_nonneg_three (d - 5) (d - 5) (d - 5) hk hk hk
  have h2 : 0 ≤ (d - 5) * (d - 5) := Int.mul_nonneg hk hk
  omega
