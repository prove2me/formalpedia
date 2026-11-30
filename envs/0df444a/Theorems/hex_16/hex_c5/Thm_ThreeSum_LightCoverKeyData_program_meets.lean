-- Prove2me | Theorems.hex_16.hex_c5.Thm_ThreeSum_LightCoverKeyData_program_meets
-- name    : ThreeSum.LightCoverKeyData.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:25:48.898291+00:00
-- url     : https://prove2.me/theorems/16c5b4b7-c858-45a0-bce3-d7c81e27ec62
-- title:
--   Light Cover Key Data: program meets
-- statement:
--   The Light Cover Key Data construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightCoverKeyData.lean#L79-L86
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightCoverKeyData.lean#L79-L86

import Definitions.hex_37.hex_a0.Def_Submission_ThreeSum_LightCoverKeys
import Definitions.hex_67.hex_7b.Def_Submission_ThreeSum_LightCoverKeyData
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_8d.hex_87.Thm_ThreeSum_LightLocalCounts_program_meets
import Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
import Theorems.hex_43.hex_d8.Thm_ThreeSum_LightLocalParameters_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_bc.hex_78.Thm_ThreeSum_LightPrimality_program_meets
import Theorems.hex_d9.hex_17.Thm_ThreeSum_LightPrimePool_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_de.hex_9e.Thm_ThreeSum_LightSelectedPrime_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_72.hex_49.Thm_ThreeSum_LightWeightDecode_program_meets
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightCoverKeyData
open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds
open LightLocalCoverTables LightLocalCoverLayout LightLocalCoverSchedule
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

theorem ThreeSum.LightCoverKeyData.program_meets {lim : Limits} {μ : ℕ → ℤ} {h J free d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+J+11 ≤ lim.depth)
    (hspace : LightCoverKeys.space free h J ≤ lim.space)
    (hword : (LightCoverKeys.word h J : ℤ) ≤ lim.word) :
    Meets lim LightCoverKeys.program 67 d [h,J,free] μ (LightCoverKeys.time h J)
      (fun r ν => r=(LightCoverKeys.keyHeader free h J : ℤ) ∧ Stored ν free h J ∧ Kept μ ν free) := by sorry
