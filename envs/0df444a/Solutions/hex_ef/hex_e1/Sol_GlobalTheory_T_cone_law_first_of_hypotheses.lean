-- Prove2me | solution 1 for GlobalTheory.T.cone_law_first_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:42:18.10151+00:00
-- url     : https://prove2.me/submissions/b2c64f2d-cbfe-4f36-b5ed-6b97793ca300

import Mathlib
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfHyp
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_d7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfPrintsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_48.Thm_GlobalTheory_ThK_LemF_coneLawA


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.ConeLawA := by
  first | exact @GlobalTheory.ThK.LemF.coneLawA | exact GlobalTheory.ThK.LemF.coneLawA | (intros; apply GlobalTheory.ThK.LemF.coneLawA <;> assumption)
end _root_.GlobalTheory.T
