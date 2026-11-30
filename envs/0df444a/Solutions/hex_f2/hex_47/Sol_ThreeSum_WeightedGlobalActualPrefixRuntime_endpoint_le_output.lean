-- Prove2me | solution 1 for ThreeSum.WeightedGlobalActualPrefixRuntime.endpoint_le_output
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:08:21.023525+00:00
-- url     : https://prove2.me/submissions/c8d587d6-ab97-49df-b58c-bbe1d59dd5a9

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Definitions.hex_a6.hex_c5.Def_Submission_ThreeSum_TernaryWantedDictionaryFiber
import Definitions.hex_a2.hex_52.Def_Submission_Weighted_Global_TernaryArenaQueryTime
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_52.hex_cc.Def_Submission_Weighted_Global_TernaryMomentReporterBudget
import Definitions.hex_40.hex_a6.Def_Submission_Weighted_Global_LightTernarySeedControllerBudget
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_45.hex_6d.Def_Submission_Weighted_Global_TernarySignedPreparationBudget
import Definitions.hex_13.hex_bf.Def_Submission_Weighted_Global_TernaryExtensionBudget
import Definitions.hex_d1.hex_5b.Def_Submission_Weighted_Global_TernaryActualPrefixRuntime
import Theorems.hex_28.hex_d2.Thm_ThreeSum_TernaryEntropyRates_actual_endpoint_count
import Theorems.hex_06.hex_b2.Thm_ThreeSum_TernaryEntropyRates_typeCount_pos
import Theorems.hex_64.hex_9f.Thm_ThreeSum_TernaryPrincipalDimensions_endpoint_charge_eq
import Theorems.hex_0e.hex_6f.Thm_ThreeSum_TernaryPrincipalDimensions_output_log_pos
import Theorems.hex_93.hex_4a.Thm_ThreeSum_WeightedGlobalEntropyRates_actual_endpoint_count
import Theorems.hex_ac.hex_d9.Thm_ThreeSum_WeightedGlobalEntropyRates_typeCount_pos
import Theorems.hex_59.hex_60.Thm_ThreeSum_WeightedGlobalOversizeDimensions_endpoint_charge_eq
import Theorems.hex_44.hex_6a.Thm_ThreeSum_WeightedGlobalOversizePrime_inflation_pos
import Theorems.hex_7b.hex_fa.Thm_ThreeSum_WeightedGlobalOversizePrime_outputSize_pos
import Theorems.hex_ca.hex_97.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_endpoint_charge_eq
import Theorems.hex_ad.hex_96.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_output_log_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualPrefixRuntime
open Light Real Filter Asymptotics
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend
open WeightedGlobalEntropyRates WeightedGlobalDimensionBounds WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace ThreeSum.WeightedGlobalActualPrefixRuntime
theorem _root_.solution {K m : ℕ} (hK : 0<K) (hgood : GoodBlock K m) :
    endpointSize m≤outputSize m :=by
  have hm:=hgood.1
  have hMp : 0<(outputSize m:ℝ) :=by exact_mod_cast WeightedGlobalOversizePrime.outputSize_pos m
  have hEp : 0<(endpointSize m:ℝ) :=by
    have hh : 0<endpointSize m :=by rw [actual_endpoint_count]; exact typeCount_pos (by decide) m
    exact_mod_cast hh
  have hS : 0≤Real.log (inflation K m:ℝ) :=Real.log_nonneg (by exact_mod_cast inflation_pos hK m)
  have hc : WeightedGlobalOversizeRates.endpointCharge K m<2 :=by
    have hh:=hgood.2.2.2.1
    norm_num [softCertificate] at hh ⊢
    linarith
  rw [←WeightedGlobalOversizeDimensions.endpoint_charge_eq hm] at hc
  have hl:= (div_lt_iff₀ (WeightedGlobalPrincipalDimensions.output_log_pos hm)).mp hc
  unfold WeightedGlobalOversizeDimensions.tableSlope at hl
  have he : Real.log (endpointSize m:ℝ)≤Real.log (outputSize m:ℝ) :=by linarith
  exact_mod_cast (Real.log_le_log_iff hEp hMp).mp he
end ThreeSum.WeightedGlobalActualPrefixRuntime
