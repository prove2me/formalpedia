-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime.PB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:47:26.89627+00:00
-- url     : https://prove2.me/submissions/6dc5df97-c7cc-45be-8d5f-1716f1fff764

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_11.hex_0e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualColoredRuntime
import Definitions.hex_c9.hex_94.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryUniformQueryTime
import Definitions.hex_82.hex_f3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualGlobalQueryRuntime
import Theorems.hex_b4.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualGlobalQueryRuntime_extraCoefficient_nonneg
import Theorems.hex_89.hex_10.Thm_ThreeSum_LightBandRawAResources_envelope_powerBound
import Theorems.hex_29.hex_c3.Thm_ThreeSum_SharedReportingBankResourceBounds_envelope_powerBound
import Definitions.hex_84.hex_53.Def_WeightedCache3SUM_Alias_851b6603dbe122fe
import Theorems.hex_96.hex_a5.Thm_ThreeSum_StageBounds_PowerBound_mono_exponent
import Theorems.hex_40.hex_5d.Thm_ThreeSum_ThreeSumParameterResources_envelope_powerBound
import Theorems.hex_ea.hex_9b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualColoredRuntime_PB
import Theorems.hex_5b.hex_e2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualColoredRuntime_envelope_powerBound
import Theorems.hex_63.hex_90.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPairMass_envelope_powerBound


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
open Light Real Filter StageBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalActualColoredRuntime
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale WeightedGlobalEntropyRates
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
theorem _root_.solution {K k c d m F D E κ B H β : ℕ} {δ : ℝ}
    (hm : 0<m) (hβ : 1<β) (hδ : 0≤δ)
    (hcarry : WeightedGlobalSignedPadding.carryExponent m β (κ:ℝ)<δ)
    (hroom : WeightedGlobalCountFrontendBudget.frontendExponent+δ≤WeightedGlobalActualColoredRuntime.exponent) :
    PowerBound (uniformTime K k c d m F D E κ B H β) WeightedGlobalActualColoredRuntime.exponent:=by
  have he:=WeightedGlobalActualColoredRuntime.envelope_powerBound hm hβ hδ hcarry
    (extraCoefficient K k c d m F D E κ B H)
    (extraCoefficient_nonneg K k c d m F D E κ B H) 10
  exact (WeightedGlobalActualColoredRuntime.PB hm hβ hδ hcarry hroom).add_same (he.mono_exponent hroom)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
