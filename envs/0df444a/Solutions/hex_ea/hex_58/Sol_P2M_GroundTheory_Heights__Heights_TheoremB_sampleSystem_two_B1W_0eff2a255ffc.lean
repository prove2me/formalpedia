-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:06:21.104531+00:00
-- url     : https://prove2.me/submissions/68358d02-7bd3-4e13-8b94-4bc1300bacec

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
theorem _root_.solution : (sampleSystem 2 (by norm_num)).thresholdB 1 = 40 := by
  simp only [VolumeSystem.thresholdB, VolumeSystem.C7, etaConstant]
  show 20 * ((1 : ℕ) : ℝ) * (1 + 2 * ‖(0 : Weight d1)‖) / (1 * min (min (1 / 2) 1) 1) = 40
  rw [norm_zero]
  norm_num
end GroundTheory.Heights₂.Heights.TheoremB
