-- Prove2me | Theorems.hex_0b.hex_2b.Thm_ThreeSum_LightBandWeightedScore_program_length
-- name    : ThreeSum.LightBandWeightedScore.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:35:08.146322+00:00
-- url     : https://prove2.me/theorems/0b2b1009-2337-49f9-82a8-5d6c97f63735
-- title:
--   Light Band Weighted Score: program length
-- statement:
--   The Light Band Weighted Score construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScore.lean#L27-L27
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScore.lean#L27-L27

import Definitions.hex_bd.hex_d4.Def_Submission_ThreeSum_LightBandWeightedScoreCell
import Definitions.hex_1b.hex_c9.Def_Submission_ThreeSum_LightBandWeightedScore
import Theorems.hex_45.hex_35.Thm_ThreeSum_LightBandWeightedScoreCell_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightBandWeightedScore
open Light BandCandidateRows BandWeightedScore
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ThreeSum.LightBandWeightedScore.program_length : program.length=17 := by sorry
