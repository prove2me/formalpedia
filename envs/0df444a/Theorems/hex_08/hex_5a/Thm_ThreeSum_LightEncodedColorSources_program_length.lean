-- Prove2me | Theorems.hex_08.hex_5a.Thm_ThreeSum_LightEncodedColorSources_program_length
-- name    : ThreeSum.LightEncodedColorSources.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:06:46.279973+00:00
-- url     : https://prove2.me/theorems/085af8cd-0c90-44ee-a01c-07273358c1a4
-- title:
--   Light Encoded Color Sources: program length
-- statement:
--   The Light Encoded Color Sources construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorSources.lean#L45-L45
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorSources.lean#L45-L45

import Definitions.hex_12.hex_ad.Def_Submission_ThreeSum_EncodedColorWantedData
import Definitions.hex_a7.hex_cc.Def_Submission_ThreeSum_EncodedColorCoverData
import Definitions.hex_69.hex_12.Def_Submission_ThreeSum_LightSourceFinitePrepared
import Definitions.hex_52.hex_3d.Def_Submission_ThreeSum_LightEncodedColorSources
import Theorems.hex_6a.hex_6a.Thm_ThreeSum_LightBalancedWanted_program_length
import Theorems.hex_c5.hex_9a.Thm_ThreeSum_LightBandPreprocessing_program_length
import Theorems.hex_a6.hex_df.Thm_ThreeSum_LightBandRawAColor_program_length
import Theorems.hex_92.hex_1d.Thm_ThreeSum_LightBlockSourceBatchProgram_program_length
import Theorems.hex_5c.hex_15.Thm_ThreeSum_LightBlockSourceCatalogProgram_program_length
import Theorems.hex_b1.hex_1e.Thm_ThreeSum_LightBlockSourceRetainedProgram_program_length
import Theorems.hex_a8.hex_24.Thm_ThreeSum_LightColorBands_program_length
import Theorems.hex_43.hex_f7.Thm_ThreeSum_LightCoverKeys_program_length
import Theorems.hex_1d.hex_f2.Thm_ThreeSum_LightGlobalKeys_program_length
import Theorems.hex_44.hex_64.Thm_ThreeSum_LightGuardedWanted_program_length
import Theorems.hex_aa.hex_31.Thm_ThreeSum_LightOriginalOffset_program_length
import Theorems.hex_5e.hex_7a.Thm_ThreeSum_LightSourceBandBanksProgram_program_length
import Theorems.hex_24.hex_87.Thm_ThreeSum_LightSourceBandHostProgram_program_length
import Theorems.hex_2f.hex_b4.Thm_ThreeSum_LightSourceBandPair_program_length
import Theorems.hex_65.hex_db.Thm_ThreeSum_LightSourceBandProgram_program_length
import Theorems.hex_5f.hex_d1.Thm_ThreeSum_LightSourceBucketBuild_program_length
import Theorems.hex_21.hex_99.Thm_ThreeSum_LightSourceBucketOriginal_program_length
import Theorems.hex_de.hex_72.Thm_ThreeSum_LightSourceBucketSetup_program_length
import Theorems.hex_eb.hex_57.Thm_ThreeSum_LightSourceControlsHostProgram_program_length
import Theorems.hex_64.hex_29.Thm_ThreeSum_LightSourceControlsProgram_program_length
import Theorems.hex_1a.hex_69.Thm_ThreeSum_LightSourceOccurrenceArray_program_length
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length
import Theorems.hex_77.hex_26.Thm_ThreeSum_LightWantedSetup_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightEncodedColorSources
open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SourceFiniteInputs
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

theorem ThreeSum.LightEncodedColorSources.program_length : program.length=81 := by sorry
