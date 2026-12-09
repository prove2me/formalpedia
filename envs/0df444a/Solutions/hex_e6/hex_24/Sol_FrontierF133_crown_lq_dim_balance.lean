-- Prove2me | solution 1 for FrontierF133.crown_lq_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:28:19.120355+00:00
-- url     : https://prove2.me/submissions/10480e14-5d2a-4439-b841-f2aabb839cb5

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (n : Nat) (hn : 3 ≤ n) :
    n + 1 + (n - 3) + 2 = 2 * n := by omega
