-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixFootprints.digits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T21:11:04.62483+00:00
-- url     : https://prove2.me/submissions/b49cfa1d-2a2b-4fdf-a108-95ddd1e7b92a

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_69.hex_31.Def_Submission_Weighted_Global_LightTernaryDimensionsBudget
import Definitions.hex_38.hex_e1.Def_Submission_ThreeSum_LightTernaryInitialBudgets
import Definitions.hex_7d.hex_8d.Def_Submission_Weighted_Global_TernaryMomentWeightBounds
import Definitions.hex_51.hex_d3.Def_Submission_Weighted_Global_TernaryArenaCapacity
import Definitions.hex_71.hex_b6.Def_Submission_ThreeSum_LightTernaryPairedPotential
import Definitions.hex_c5.hex_c7.Def_Submission_Weighted_Global_TernaryMomentChannelResources
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_a5.hex_a5.Def_Submission_Weighted_Global_TernaryArenaPrefixFootprints
import Theorems.hex_47.hex_0a.Thm_ThreeSum_WeightedGlobalArenaPrefixFootprints_Uniform_mono
import Theorems.hex_23.hex_78.Thm_ThreeSum_WeightedGlobalArenaPrefixFootprints_inputN
import Theorems.hex_9b.hex_53.Thm_ThreeSum_WeightedGlobalArenaPrefixFootprints_inputU
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_11.hex_cf.Thm_Light_Need_Ok_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_37.hex_d6.Thm_Light_SolvedIn_mono
import Theorems.hex_0f.hex_df.Thm_ThreeSum_LightWeightedGlobalDimensions_J_le
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_04.hex_00.Thm_ThreeSum_StageBounds_PowerBound_mul
import Theorems.hex_f4.hex_94.Thm_ThreeSum_StageBounds_PowerBound_pow


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
attribute [local semireducible] Uniform

namespace ThreeSum.WeightedGlobalArenaPrefixFootprints
theorem _root_.solution {M b : ℕ} (hM : 1<M) (hb : 1<b) :
    Uniform M (fun n U _=>LightWeightedGlobalDimensions.J M b n U) := by
  refine (((inputN M |>.pow 2).add ((Uniform.const M 4).mul (inputU M))).add (Uniform.const M 3)).mono ?_
  intro n U j hj
  exact LightWeightedGlobalDimensions.J_le hM hb n U
end ThreeSum.WeightedGlobalArenaPrefixFootprints
