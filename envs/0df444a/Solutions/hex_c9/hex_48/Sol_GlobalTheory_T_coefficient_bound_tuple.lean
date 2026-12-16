-- Prove2me | solution 1 for GlobalTheory.T.coefficient_bound_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:10:30.304912+00:00
-- url     : https://prove2.me/submissions/87a6e301-7c0b-4eb5-b06f-930d38fa28d3

import Mathlib
import Definitions.hex_a5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallBoundTuple
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_3d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallBoundTupleStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_99.hex_09.Thm_GlobalTheory_BigOn_Exp_TupLe_CoefPf_coefSt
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
theorem _root_.solution : GlobalTheory.BigOn.Exp.TupLe.CoefSt := by
  first | exact @GlobalTheory.BigOn.Exp.TupLe.CoefPf.coefSt | exact GlobalTheory.BigOn.Exp.TupLe.CoefPf.coefSt | (intros; apply GlobalTheory.BigOn.Exp.TupLe.CoefPf.coefSt <;> assumption)
end _root_.GlobalTheory.T
