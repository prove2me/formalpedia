-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t09_bipyr_d_4m_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:32:58.185957+00:00
-- url     : https://prove2.me/submissions/d195bb9d-a8c2-41d9-9103-48e9a7bbe8ef

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 2 + 1 + 1 = n + 2 := by omega
