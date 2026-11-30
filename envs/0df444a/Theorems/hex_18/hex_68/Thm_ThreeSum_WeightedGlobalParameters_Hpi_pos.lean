-- Prove2me | Theorems.hex_18.hex_68.Thm_ThreeSum_WeightedGlobalParameters_Hpi_pos
-- name    : ThreeSum.WeightedGlobalParameters.Hpi_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:53:11.889878+00:00
-- url     : https://prove2.me/theorems/18680fe0-71a3-4238-922d-461d1f6cca18
-- title:
--   Weighted Global Parameters: Hpi pos
-- statement:
--   The Weighted Global Parameters construction uses the Hpi pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/GlobalParameters.lean#L118-L118
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/GlobalParameters.lean#L118-L118

import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ThreeSum.WeightedGlobalParameters.Hpi_pos : 0<Hpi := by sorry
