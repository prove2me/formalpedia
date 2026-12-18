-- Prove2me | solution 1 for GlobalTheory.T.theta_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:59:44.021083+00:00
-- url     : https://prove2.me/submissions/06ad3eb1-8cb8-4823-8beb-11b698fd9db0

import Mathlib
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorization
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorizationStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b5.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux2_factor
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d9.hex_fc.Thm_GlobalTheory_OddRank_factor
import Theorems.hex_71.hex_9b.Thm_GlobalTheory_ThetaFacMain_factor
import Theorems.hex_83.hex_a7.Thm_GlobalTheory_VacFactor_factor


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
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.Factor := by
  first | exact @GlobalTheory.ThetaFacMain.factor | exact GlobalTheory.ThetaFacMain.factor | (intros; apply GlobalTheory.ThetaFacMain.factor <;> assumption)
end _root_.GlobalTheory.T
