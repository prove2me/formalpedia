-- Prove2me | Theorems.hex_16.hex_a5.Thm_ThreeSum_WeightedGlobalArenaAllocationResources_polyNeed
-- name    : ThreeSum.WeightedGlobalArenaAllocationResources.polyNeed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T22:07:49.733209+00:00
-- url     : https://prove2.me/theorems/16a541c9-9e06-4d52-b713-7d160d01de1e
-- title:
--   Weighted Global Arena Allocation Resources: poly Need
-- statement:
--   The Weighted Global Arena Allocation Resources construction uses the poly Need property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaAllocationResources.lean#L35-L55
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaAllocationResources.lean#L35-L55

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_71.hex_d6.Def_Submission_Weighted_Global_TernaryArenaAllocation
import Definitions.hex_a4.hex_e7.Def_Submission_Weighted_Global_TernaryArenaAllocationResources
import Theorems.hex_61.hex_00.Thm_ThreeSum_WeightedFrontendResources_polyNeed
import Theorems.hex_83.hex_14.Thm_ThreeSum_WeightedGlobalFrontendResources_polyNeed
import Theorems.hex_68.hex_7e.Thm_ThreeSum_WeightedGlobalMomentChannelResources_polyNeed
import Theorems.hex_08.hex_5c.Thm_ThreeSum_WeightedGlobalMomentDetectorResources_polyNeed

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaAllocationResources
open Light WeightedGlobalArenaLayout WeightedGlobalArenaAllocation
open WeightedGlobalCoverGoodMaps
variable {p m F : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaAllocationResources.polyNeed {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (A : Allocation maps τ cap M b K H drift scale) : PolyNeed (need A) := by sorry
