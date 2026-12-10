-- Prove2me | solution 1 for OddDoubledOddSNFCore.t15_doubled_o4_snf_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:22:56.03115+00:00
-- url     : https://prove2.me/submissions/e5cc1ded-17b9-4e6a-a495-ae520d92c182

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    2 + 5 + 1 + 62 = doubledVertexCount 4 ∧
    40 + 14 + 2 + 8 + 4 + 1 + 1 = doubledVertexCount 4 := by decide
