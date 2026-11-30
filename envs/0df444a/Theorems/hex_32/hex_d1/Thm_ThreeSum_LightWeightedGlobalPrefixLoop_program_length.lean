-- Prove2me | Theorems.hex_32.hex_d1.Thm_ThreeSum_LightWeightedGlobalPrefixLoop_program_length
-- name    : ThreeSum.LightWeightedGlobalPrefixLoop.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:54:18.497428+00:00
-- url     : https://prove2.me/theorems/32d1a3a0-63d5-40e2-8047-a553e79a7cc4
-- title:
--   Light Weighted Global Prefix Loop: program length
-- statement:
--   The Light Weighted Global Prefix Loop construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPrefixLoop.lean#L124-L126
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPrefixLoop.lean#L124-L126

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_b3.hex_f7.Def_Submission_Weighted_Global_LightTernarySeedController
import Definitions.hex_95.hex_4c.Def_Submission_Weighted_Global_LightTernaryPrefixSetup
import Definitions.hex_12.hex_fe.Def_Submission_ThreeSum_LightTernaryInitialKeys
import Definitions.hex_06.hex_1c.Def_Submission_ThreeSum_LightTernaryCommitKeys
import Definitions.hex_f3.hex_e0.Def_Submission_ThreeSum_LightTernaryCommitSpan
import Definitions.hex_4f.hex_d5.Def_Submission_ThreeSum_LightTernaryRepeatWord
import Definitions.hex_86.hex_95.Def_Submission_ThreeSum_LightTernaryBudgetStep
import Definitions.hex_db.hex_af.Def_Submission_Weighted_Global_LightTernaryPrefixLoop
import Theorems.hex_61.hex_71.Thm_ThreeSum_LightOriginalCollisionScore_program_length
import Theorems.hex_aa.hex_31.Thm_ThreeSum_LightOriginalOffset_program_length
import Theorems.hex_5f.hex_d1.Thm_ThreeSum_LightSourceBucketBuild_program_length
import Theorems.hex_de.hex_72.Thm_ThreeSum_LightSourceBucketSetup_program_length
import Theorems.hex_2c.hex_2e.Thm_ThreeSum_LightStoredSpan_program_length
import Theorems.hex_77.hex_26.Thm_ThreeSum_LightWantedSetup_program_length
import Theorems.hex_55.hex_10.Thm_ThreeSum_LightWeightedBankAssembly_program_length
import Theorems.hex_c9.hex_95.Thm_ThreeSum_LightWeightedBankStages_program_length
import Theorems.hex_2f.hex_44.Thm_ThreeSum_LightWeightedCountFrontend_program_length
import Theorems.hex_e9.hex_26.Thm_ThreeSum_LightWeightedGlobalSeedController_program_length
import Theorems.hex_78.hex_62.Thm_ThreeSum_LightWeightedGlobalSeedScore_program_length
import Theorems.hex_ae.hex_37.Thm_ThreeSum_LightWeightedGlobalTensorDriver_program_length
import Theorems.hex_b8.hex_a6.Thm_ThreeSum_LightWeightedGroupBankStep_program_length
import Theorems.hex_45.hex_fb.Thm_ThreeSum_LightWeightedGroupedBanks_program_length
import Theorems.hex_7a.hex_a3.Thm_ThreeSum_LightWeightedNearPair_program_length
import Theorems.hex_5f.hex_64.Thm_ThreeSum_LightWeightedNearSetup_program_length
import Theorems.hex_6c.hex_91.Thm_ThreeSum_LightWeightedPreparedWanted_program_length
import Theorems.hex_02.hex_46.Thm_ThreeSum_LightWeightedSourceCountHost_program_length
import Theorems.hex_59.hex_b7.Thm_ThreeSum_LightWeightedWantedQuery_program_length
import Theorems.hex_ea.hex_a4.Thm_ThreeSum_LightWeightedWantedRows_program_length
attribute [local simp] ThreeSum.LightOriginalCollisionScore.program_length
attribute [local simp] ThreeSum.LightStoredSpan.program_length
attribute [local simp] ThreeSum.LightWeightedBankAssembly.program_length
attribute [local simp] ThreeSum.LightWeightedBankStages.program_length
attribute [local simp] ThreeSum.LightWeightedCountFrontend.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedController.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.program_length
attribute [local simp] ThreeSum.LightWeightedGroupedBanks.program_length
attribute [local simp] ThreeSum.LightWeightedNearPair.program_length
attribute [local simp] ThreeSum.LightWeightedNearSetup.program_length
attribute [local simp] ThreeSum.LightWeightedPreparedWanted.program_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.program_length
attribute [local simp] ThreeSum.LightWeightedWantedQuery.program_length
attribute [local simp] ThreeSum.LightWeightedWantedRows.program_length


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalPrefixLoop
open Light
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

theorem ThreeSum.LightWeightedGlobalPrefixLoop.program_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (program p R S K raws words maps xl yl zl xr yr zr).length=197 := by sorry
