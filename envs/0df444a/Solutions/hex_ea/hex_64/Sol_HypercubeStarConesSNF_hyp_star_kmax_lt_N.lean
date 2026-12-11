-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_kmax_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:19:10.001965+00:00
-- url     : https://prove2.me/submissions/10e26715-98e2-4c9f-a7ab-eaf7afb715da

import Theorems.hex_e0.hex_9a.Thm_HypercubeStarConesSNF_pow2_gt_succ

open HypercubeStarConesSNF

theorem solution (d m : Nat) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    d + m + d * m < 2 ^ d * (m + 1) - 1 := by
  have hlt : d + 1 < 2 ^ d := pow2_gt_succ d hd
  have hdiff : d + 2 ≤ 2 ^ d := hlt
  have hmul : (d + 2) * (m + 1) ≤ 2 ^ d * (m + 1) := Nat.mul_le_mul_right (m + 1) hdiff
  have hadd : (d + 1) * (m + 1) + (m + 1) = (d + 2) * (m + 1) := by
    rw [Nat.add_mul (d + 1) 1 (m + 1), Nat.one_mul]
  have hprod : d + m + d * m + 1 = (d + 1) * (m + 1) := by
    rw [Nat.add_mul d 1 (m + 1), Nat.one_mul, Nat.mul_add d m 1, Nat.mul_one]
    omega
  omega
