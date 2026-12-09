-- Prove2me | solution 1 for DistanceLaplacianCore.wheel_even_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:59:41.964862+00:00
-- url     : https://prove2.me/submissions/a70f2d27-bf77-49d6-9a95-061a34dfc2c4

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (m : Nat) (hm : 2 ≤ m) :
    (2 * m - 2) + 1 + 1 + 1 = 2 * m + 1 := by
  omega
