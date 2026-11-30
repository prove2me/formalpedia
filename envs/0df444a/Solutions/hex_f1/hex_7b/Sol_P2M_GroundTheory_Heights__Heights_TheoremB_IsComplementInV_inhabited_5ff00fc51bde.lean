-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_IsComplementInV_inhabited_5ff00fc51bde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:51.032977+00:00
-- url     : https://prove2.me/submissions/b71cfbd5-f1e2-4adf-a3fd-e44782e7a048

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_57.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_exists_complement_of_le_976f1511e062
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_uSpace_le_vSpace_rankTwo_25fcee178a13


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
namespace IsComplementInV
theorem _root_.solution : ∃ V' : Submodule ℝ (LamPoly d1), IsComplementInV d1 V' :=
  exists_complement_of_le uSpace_le_vSpace_rankTwo
end IsComplementInV
end GroundTheory.Heights₂.Heights.TheoremB
