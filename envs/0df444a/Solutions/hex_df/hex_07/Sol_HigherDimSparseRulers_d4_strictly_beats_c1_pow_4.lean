-- Prove2me | solution 1 for HigherDimSparseRulers.d4_strictly_beats_c1_pow_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:39:58.811427+00:00
-- url     : https://prove2.me/submissions/6a15d162-094f-4f4a-9f81-cdfcd23fec75

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    32 * (10000 : Nat) ^ 4 < (24344 : Nat) ^ 4 := by
  decide
