-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:17:32.338092+00:00
-- url     : https://prove2.me/submissions/7d0f4c36-9eea-460b-afe6-fbf2197b8ba4

import Theorems.hex_8c.hex_55.Thm_FoldedCubeStarConesSNF_mul_le_mul_both
import Theorems.hex_a4.hex_24.Thm_FoldedCubeStarConesSNF_pow2_ge_8

open FoldedCubeStarConesSNF

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    25 ≤ a + 2 ^ d * (m + 1) := by
  have hpow : 8 ≤ 2 ^ d := pow2_ge_8 d hd
  have hprod : 24 ≤ 2 ^ d * (m + 1) := mul_le_mul_both hpow (by omega : 3 ≤ m + 1)
  omega
