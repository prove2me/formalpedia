-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t14_pal20_rank_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:58:24.280739+00:00
-- url     : https://prove2.me/submissions/c616a123-1539-48f3-850d-a1e44365dc66

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    hadAdjRank 20 = 42 ∧ hadDistRankGe8 20 = 41 ∧ hadDistNullGe8 20 = 39 := by decide
