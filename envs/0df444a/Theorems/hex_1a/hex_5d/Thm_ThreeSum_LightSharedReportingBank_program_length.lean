-- Prove2me | Theorems.hex_1a.hex_5d.Thm_ThreeSum_LightSharedReportingBank_program_length
-- name    : ThreeSum.LightSharedReportingBank.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:30:34.110148+00:00
-- url     : https://prove2.me/theorems/1a5d9331-7e6a-4eca-99aa-e68e0cb1f565
-- title:
--   Light Shared Reporting Bank: program length
-- statement:
--   The Light Shared Reporting Bank construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingBank.lean#L49-L49
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingBank.lean#L49-L49

import Definitions.hex_9a.hex_10.Def_Submission_ThreeSum_LightSharedReportingPair
import Definitions.hex_1c.hex_cf.Def_Submission_ThreeSum_SharedReportingBankRows
import Definitions.hex_c6.hex_69.Def_Submission_ThreeSum_LightSharedReportingBank
import Theorems.hex_92.hex_1d.Thm_ThreeSum_LightBlockSourceBatchProgram_program_length
import Theorems.hex_5c.hex_15.Thm_ThreeSum_LightBlockSourceCatalogProgram_program_length
import Theorems.hex_b1.hex_1e.Thm_ThreeSum_LightBlockSourceRetainedProgram_program_length
import Theorems.hex_36.hex_e5.Thm_ThreeSum_LightSharedReportingCell_program_length
import Theorems.hex_6b.hex_e6.Thm_ThreeSum_LightSharedReportingEntry_program_length
import Theorems.hex_6d.hex_c0.Thm_ThreeSum_LightSharedReportingLevels_program_length
import Theorems.hex_50.hex_27.Thm_ThreeSum_LightSharedReportingPair_program_length
import Theorems.hex_21.hex_99.Thm_ThreeSum_LightSourceBucketOriginal_program_length
import Theorems.hex_1a.hex_69.Thm_ThreeSum_LightSourceOccurrenceArray_program_length
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightSharedReportingBank
open Light GlobalEncoding SharedReportingBankLayout SharedReportingBankLevels
open SharedReportingBankRows
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

theorem ThreeSum.LightSharedReportingBank.program_length : program.length=67 := by sorry
