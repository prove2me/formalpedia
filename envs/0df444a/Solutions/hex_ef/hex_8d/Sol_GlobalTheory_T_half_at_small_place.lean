-- Prove2me | solution 1 for GlobalTheory.T.half_at_small_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:02:01.812204+00:00
-- url     : https://prove2.me/submissions/6ba0bd2c-2c13-42cd-bd00-83cd7e4e5f4c

import Mathlib
import Definitions.hex_96.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_50.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_HalfLabels_halfAt_inRange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : InRange fun Fm x _ i p j P _ w => SmallAt p j P w → HalfAt (Fm.D x i) (Formalism.EigenvalueLevelCeiling.plc w) := by
  first | exact @GlobalTheory.HalfLabels.halfAt_inRange | exact GlobalTheory.HalfLabels.halfAt_inRange | (intros; apply GlobalTheory.HalfLabels.halfAt_inRange <;> assumption)
end _root_.GlobalTheory.T
