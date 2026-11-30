-- Prove2me | Theorems.hex_13.hex_1a.Thm_ThreeSum_BlockSourceSharing_sourceCells_le_encoderCount
-- name    : ThreeSum.BlockSourceSharing.sourceCells_le_encoderCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:38:49.024688+00:00
-- url     : https://prove2.me/theorems/131a54b4-a0fd-464f-a68b-df2d3c67ff42
-- title:
--   Block Source Sharing: source Cells le encoder Count
-- statement:
--   The Block Source Sharing construction uses the source Cells le encoder Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockSourceSharing.lean#L79-L84
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockSourceSharing.lean#L79-L84

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_e3.hex_c4.Def_Submission_ThreeSum_LightSourceGather
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_d3.hex_be.Def_Submission_ThreeSum_BlockSourceSharing
set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceSharing
open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds

theorem ThreeSum.BlockSourceSharing.sourceCells_le_encoderCount (n : ℕ) :
    sourceCells n ≤ (mu n+1)*encoderCount n := by sorry
