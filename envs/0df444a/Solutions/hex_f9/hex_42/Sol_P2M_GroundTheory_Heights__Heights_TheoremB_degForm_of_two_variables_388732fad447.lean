-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_degForm_of_two_variables_388732fad447
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:13:37.001738+00:00
-- url     : https://prove2.me/submissions/b0964d1e-f813-4ceb-8fc9-16230cbc3ebd

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume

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
theorem _root_.solution : DegForm d1 1 := by
  refine ⟨zero_le_one, ?_⟩
  rw [degPoly_eq_sub_of_two_variables, blockVandermonde_rankTwo, map_one, one_mul]
end GroundTheory.Heights₂.Heights.TheoremB
