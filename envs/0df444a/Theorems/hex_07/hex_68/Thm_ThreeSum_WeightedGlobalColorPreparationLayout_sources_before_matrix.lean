-- Prove2me | Theorems.hex_07.hex_68.Thm_ThreeSum_WeightedGlobalColorPreparationLayout_sources_before_matrix
-- name    : ThreeSum.WeightedGlobalColorPreparationLayout.sources_before_matrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:09:14.684393+00:00
-- url     : https://prove2.me/theorems/07682625-5c1a-40d1-b51e-c65796be100e
-- title:
--   Weighted Global Color Preparation Layout: sources before matrix
-- statement:
--   The Weighted Global Color Preparation Layout construction uses the sources before matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColorPreparationLayout.lean#L58-L65
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColorPreparationLayout.lean#L58-L65

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e0.hex_db.Def_Submission_Weighted_Global_LightTernaryColorPreparation
import Definitions.hex_ee.hex_0d.Def_Submission_Weighted_Global_TernaryColorPreparationLayout
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalColorPreparationLayout
open LightWeightedGlobalColorPreparation
set_option maxHeartbeats 1000000

theorem ThreeSum.WeightedGlobalColorPreparationLayout.sources_before_matrix (free n W : ℕ) :
    LightTernaryColorPrelude.av free n+n≤bMatrix free n W ∧
    LightTernaryColorPrelude.bv free n+n≤bMatrix free n W ∧
    LightTernaryColorPrelude.cv free n+n≤bMatrix free n W := by sorry
