-- Prove2me | Theorems.hex_34.hex_03.Thm_ThreeSum_WeightedGlobalArenaPairModel_left_occurrence
-- name    : ThreeSum.WeightedGlobalArenaPairModel.left_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T17:31:03.278738+00:00
-- url     : https://prove2.me/theorems/34039f79-2a1f-4d40-8a73-f8c63ae23e0e
-- title:
--   Weighted Global Arena Pair Model: left occurrence
-- statement:
--   The Weighted Global Arena Pair Model construction uses the left occurrence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPairModel.lean#L50-L61
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPairModel.lean#L50-L61

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_49.hex_cb.Def_Submission_Weighted_Global_TernaryArenaSourceModel
import Definitions.hex_1d.hex_8b.Def_Submission_Weighted_Global_TernaryArenaQueryNative
import Definitions.hex_fc.hex_b9.Def_Submission_Weighted_Global_TernaryNativePairMoments
import Definitions.hex_19.hex_8a.Def_Submission_Weighted_Global_TernaryArenaPairModel
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPairModel
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaSourceSetup
open WeightedGlobalNativePairMoments WeightedGlobalArenaSourceModel TernaryCoverLocal
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input)
variable {maps τ cap localQ I}

theorem ThreeSum.WeightedGlobalArenaPairModel.left_occurrence {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    (fun t => (WeightedGlobalCanonicalSourceBank.block false maps cap (leftIndex x) t).1)=
      (fun t => (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1) := by sorry
