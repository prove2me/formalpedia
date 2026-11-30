-- Prove2me | solution 1 for ThreeSum.WeightedGlobalConcreteProfile.Profile.color_powerBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T01:47:31.731767+00:00
-- url     : https://prove2.me/submissions/a01d3349-98a7-46af-838f-9f4b2b62c5b3

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_9f.hex_17.Def_Submission_Weighted_Global_TernaryConcreteProfile
import Definitions.hex_68.hex_35.Def_Submission_Weighted_Global_TernaryActualGlobalQueryRuntime
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_a8.hex_4a.Def_Submission_ThreeSum_TernarySolverEndBridge
import Definitions.hex_3e.hex_28.Def_Submission_Weighted_Global_TernaryProfileRuntime
import Theorems.hex_1e.hex_93.Thm_ThreeSum_WeightedGlobalActualColoredRuntime_PB
import Theorems.hex_e5.hex_03.Thm_ThreeSum_WeightedGlobalActualColoredRuntime_selected_room
import Theorems.hex_94.hex_d1.Thm_ThreeSum_WeightedGlobalActualGlobalQueryRuntime_PB


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalConcreteProfile ThreeSum.WeightedGlobalConcreteProfile.Profile
open Light StageBounds WeightedGlobalLocalParameters WeightedGlobalActualColoredRuntime
open WeightedGlobalActualPrefixRuntime WeightedGlobalOversizeOverhead Filter
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {κ : ℕ}
namespace ThreeSum.WeightedGlobalConcreteProfile.Profile
theorem _root_.solution (P : Profile κ) : PowerBound P.colorTime exponent := by
  have hδ : 0≤microAllowance P.K := by unfold microAllowance; positivity
  have hroom := (selected_room P.large).le
  exact WeightedGlobalActualGlobalQueryRuntime.PB
    P.blockPositive P.radix_gt_one hδ P.carry hroom
end ThreeSum.WeightedGlobalConcreteProfile.Profile
