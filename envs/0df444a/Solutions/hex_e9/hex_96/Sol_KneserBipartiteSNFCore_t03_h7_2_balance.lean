-- Prove2me | solution 1 for KneserBipartiteSNFCore.t03_h7_2_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:09:26.681482+00:00
-- url     : https://prove2.me/submissions/7c4fcea0-53a5-4d55-a372-4b38bb4879cc

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution : k2Rank 7 + k2Nullity 7 = 2 * edgeCount 7 ∧ 2 + 20 + 5 + 1 + 14 = 42 := by decide
