-- Prove2me | solution 1 for GlobalTheory.T.finiteDoubleClasses_rational_liftFormsLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:02:05.406809+00:00
-- url     : https://prove2.me/submissions/13427128-082d-44ac-886a-ce76ce60039c

import Mathlib
import Definitions.hex_1d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleClassesRationalLiftFormsLevel
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleClassesRationalLiftFormsLevelStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_FrameOf_classesAt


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
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
    {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz) (j : Fin D.R.m) (t : p.P.T),
    ClassesAt p j t := by
  first | exact @GlobalTheory.FrameOf.classesAt | exact GlobalTheory.FrameOf.classesAt | (intros; apply GlobalTheory.FrameOf.classesAt <;> assumption)
end _root_.GlobalTheory.T
