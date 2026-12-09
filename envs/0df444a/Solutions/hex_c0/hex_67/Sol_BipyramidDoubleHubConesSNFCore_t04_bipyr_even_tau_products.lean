-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t04_bipyr_even_tau_products
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:31:33.649662+00:00
-- url     : https://prove2.me/submissions/fb93324c-6d75-44c8-81ca-2fb1593e3b83

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    2 * 8 * 24 = 6 * 4 * chebU2 2 ^ 2 ∧
    3 * 15 * 180 = 6 * 6 * chebU2 3 ^ 2 ∧
    4 * 112 * 336 = 6 * 8 * chebU2 4 ^ 2 ∧
    9 * 40545 * 486540 = 6 * 18 * chebU2 9 ^ 2 := by decide
