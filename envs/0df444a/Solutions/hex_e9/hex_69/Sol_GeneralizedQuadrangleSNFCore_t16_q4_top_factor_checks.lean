-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t16_q4_top_factor_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:49:39.443693+00:00
-- url     : https://prove2.me/submissions/fa37f28a-dc9a-4bb9-b5a5-11b38e4ab750

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    66 * 4 = 264 ∧ 76 * 5 = 380 ∧ 148 * 15 = 2220 := by decide
