-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TopSqueeze_hypotheses_inhabited_4f2aac97e0e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:21.211915+00:00
-- url     : https://prove2.me/submissions/782cb46d-c970-4be4-861b-2688b393a648

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_f9.hex_42.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degForm_of_two_variables_388732fad447
import Theorems.hex_1d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TopSqueeze
theorem _root_.solution :
    TheoremWSetting d1 (sampleSystem 2 (by norm_num)) 1 40 0 0 ∧ DegForm d1 1 :=
  ⟨TheoremWSetting.inhabited, degForm_of_two_variables⟩
end TopSqueeze
end GroundTheory.Heights₂.Heights.TheoremB
