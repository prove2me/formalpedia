-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t15_cheb_u_r_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:34:28.395506+00:00
-- url     : https://prove2.me/submissions/981dd7d0-4a73-4547-9dc9-f7e606054721

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    chebU2 7 = 41 * 71 ∧ chebU2 9 = 153 * 265 := by decide
