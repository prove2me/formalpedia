-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t01_cheb_r_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:30:43.435178+00:00
-- url     : https://prove2.me/submissions/a27e47bb-7677-499b-ae13-407c0ec0f670

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    chebR 2 = 19 ∧ chebR 3 = 71 ∧ chebR 4 = 265 ∧ chebR 5 = 989 ∧ chebR 7 = 13775 := by decide
