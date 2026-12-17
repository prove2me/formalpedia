-- Prove2me | solution 1 for GlobalTheory.T.flat_bound_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:18:40.793649+00:00
-- url     : https://prove2.me/submissions/13e16c4a-6b52-42bb-9fae-5f3821ac4530

import Mathlib
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceBoundTuple
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceBoundTupleStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e4.hex_5c.Thm_GlobalTheory_BigOn_Exp_TupLe_flatSt_holds
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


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
theorem _root_.solution : GlobalTheory.BigOn.Exp.TupLe.FlatSt := by
  first | exact @GlobalTheory.BigOn.Exp.TupLe.flatSt_holds | exact GlobalTheory.BigOn.Exp.TupLe.flatSt_holds | (intros; apply GlobalTheory.BigOn.Exp.TupLe.flatSt_holds <;> assumption)
end _root_.GlobalTheory.T
