-- Prove2me | solution 1 for GlobalTheory.T.twisted_conj_fix_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:41:28.200172+00:00
-- url     : https://prove2.me/submissions/8215edc7-f812-4529-ad5a-1109678dbd0c

import Mathlib
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjFixAt
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjFixAtStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d2.hex_81.Thm_GlobalTheory_BigOn_Exp_TwConj_fixAt_holds
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.RayClassFieldSt → TwAdm → GlobalTheory.BigOn.Exp.TwConj.FixAt := by
  first | exact @GlobalTheory.BigOn.Exp.TwConj.fixAt_holds | exact GlobalTheory.BigOn.Exp.TwConj.fixAt_holds | (intros; apply GlobalTheory.BigOn.Exp.TwConj.fixAt_holds <;> assumption)
end _root_.GlobalTheory.T
