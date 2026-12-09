-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_dq_mod4_3_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:01:06.622471+00:00
-- url     : https://prove2.me/submissions/991b40f5-b2ea-4881-966a-841e822e77a8

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
import Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 + (d - 2) + 1 + (2 ^ d - 2 * d - 2) + 1 + (d - 2) + 2 = 2 ^ d := by
  have h := pow2_ge_linear_bound d hd
  omega
