-- Prove2me | solution 1 for KneserBipartiteSNFCore.t05_h9_2_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:14:19.402402+00:00
-- url     : https://prove2.me/submissions/6df2cfa3-7f57-42a4-9d09-7db173322eb6

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution : k2Rank 9 + k2Nullity 9 = 2 * edgeCount 9 ∧ 2 + 35 + 7 + 1 + 27 = 72 := by decide
