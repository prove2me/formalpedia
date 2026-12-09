-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t12_bipyr_adj_4m_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:33:43.142484+00:00
-- url     : https://prove2.me/submissions/9855fe07-ebbe-482c-9482-14364c6ffcf7

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 3 = n + 2 := by omega
