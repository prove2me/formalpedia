-- Prove2me | solution 1 for GlobalTheory.HalfLabels.halfAt_inRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T21:02:05.203986+00:00
-- url     : https://prove2.me/submissions/6f49d7cf-c80e-487a-9547-053df29a2fc9

import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_96.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlace
import Theorems.hex_ac.hex_13.Thm_GlobalTheory_HalfLabels_halfAt_all
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_BigTop_EvPt_of_forall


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfLabels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfLabels
theorem _root_.solution : InRange fun Fm x _ i p j P _ w => SmallAt p j P w → HalfAt (Fm.D x i) (Formalism.EigenvalueLevelCeiling.plc w) := by
  refine ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ _ _ => ?_⟩⟩
  exact EvPt.of_forall fun x _ i _ _ _ _ _ _ _ _ w _ _ _ => halfAt_all (Fm.D x i) (Formalism.EigenvalueLevelCeiling.plc w)
end GlobalTheory.HalfLabels
