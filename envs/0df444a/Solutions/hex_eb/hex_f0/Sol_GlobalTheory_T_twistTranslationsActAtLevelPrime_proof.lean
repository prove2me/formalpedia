-- Prove2me | solution 1 for GlobalTheory.T.twistTranslationsActAtLevelPrime_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:58:07.738311+00:00
-- url     : https://prove2.me/submissions/9495b04f-62ab-4ca5-b045-9620e6186e4d

import Mathlib
import Definitions.hex_f1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistTranslationsActAtLevelPrimeProof
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistTranslationsActAtLevelPrimeProofStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_07.hex_4a.Thm_GlobalTheory_AdForm_TransAct_twTransAct
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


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
theorem _root_.solution : GlobalTheory.AdForm.TwTrans' := by
  first | exact @GlobalTheory.AdForm.TransAct.twTransAct | exact GlobalTheory.AdForm.TransAct.twTransAct | (intros; apply GlobalTheory.AdForm.TransAct.twTransAct <;> assumption)
end _root_.GlobalTheory.T
