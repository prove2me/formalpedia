-- Prove2me | Theorems.hex_41.hex_5c.Thm_ThreeSum_WeightedGlobalOversizeOverhead_baseFactor_pos
-- name    : ThreeSum.WeightedGlobalOversizeOverhead.baseFactor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:03:23.799227+00:00
-- url     : https://prove2.me/theorems/415c1933-e70e-435a-999a-678e49e9b9e3
-- title:
--   Weighted Global Oversize Overhead: base Factor pos
-- statement:
--   The Weighted Global Oversize Overhead construction uses the base Factor pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeOverhead.lean#L107-L112
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeOverhead.lean#L107-L112

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_fb.hex_e2.Def_Submission_Weighted_Global_TernaryOversizeRates
import Definitions.hex_f6.hex_45.Def_Submission_Weighted_Global_TernaryRadixOverhead
import Definitions.hex_cf.hex_cc.Def_Submission_Weighted_Global_TernaryOversizeOverhead
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeOverhead
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters TernaryCoverLocal WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalCoverFrequency WeightedGlobalCoverCapParameters
open scoped Topology
set_option maxHeartbeats 1000000

theorem ThreeSum.WeightedGlobalOversizeOverhead.baseFactor_pos (K k c d m : ℕ) : 0 < baseFactor K k c d m := by sorry
