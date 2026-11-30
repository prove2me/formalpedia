-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel.lowerWord_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:12:23.829866+00:00
-- url     : https://prove2.me/submissions/1273e65e-2460-4e93-82c5-fd59caaac57a

import Definitions.hex_79.hex_ea.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Cache
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_82.hex_92.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankStageModel
import Theorems.hex_ef.hex_5a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankStageModel_lowerWord_of_le
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
theorem _root_.solution {N : ℕ} (R : TritWord N) (i : Fin N) :
    lowerWord R i 0=Function.update R i 0 := by
  apply lowerWord_of_le
  exact Fin.zero_le _
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
