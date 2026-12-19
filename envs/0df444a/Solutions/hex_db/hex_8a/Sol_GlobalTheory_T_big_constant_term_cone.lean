-- Prove2me | solution 1 for GlobalTheory.T.big_constant_term_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:33:09.870202+00:00
-- url     : https://prove2.me/submissions/8b4f6a2a-b213-4742-bce6-dbfa9637a2fe

import Mathlib
import Definitions.hex_fb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermCone
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermConeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_00.hex_0c.Thm_GlobalTheory_ThK_ctBigCone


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
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.CTBigCone := by
  first | exact @GlobalTheory.ThK.ctBigCone | exact GlobalTheory.ThK.ctBigCone | (intros; apply GlobalTheory.ThK.ctBigCone <;> assumption)
end _root_.GlobalTheory.T
