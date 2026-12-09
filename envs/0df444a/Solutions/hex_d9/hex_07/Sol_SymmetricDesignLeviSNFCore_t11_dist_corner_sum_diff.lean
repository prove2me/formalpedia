-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t11_dist_corner_sum_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:48:43.59452+00:00
-- url     : https://prove2.me/submissions/f755e16b-b844-4bc7-8ac8-550d9d13104c

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (v k : Nat) (h1 : 5 * v >= 2 * k + 2) (h2 : v + 2 >= 2 * k) :
    (5 * v - 2 * k - 2) + (v + 2 - 2 * k) = 6 * v - 4 * k := by omega
