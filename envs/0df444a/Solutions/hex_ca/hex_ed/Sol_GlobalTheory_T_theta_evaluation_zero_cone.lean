-- Prove2me | solution 1 for GlobalTheory.T.theta_evaluation_zero_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:58:07.246297+00:00
-- url     : https://prove2.me/submissions/f433e19a-71b9-4e72-95f0-60ca6c24383f

import Mathlib
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroCone
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ae.hex_8f.Thm_GlobalTheory_ThK_EvMaps_evZero_evCone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.EvZero ∧ GlobalTheory.ThK.EvCone := by
  first | exact @GlobalTheory.ThK.EvMaps.evZero_evCone | exact GlobalTheory.ThK.EvMaps.evZero_evCone | (intros; apply GlobalTheory.ThK.EvMaps.evZero_evCone <;> assumption)
end _root_.GlobalTheory.T
