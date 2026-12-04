-- Prove2me | solution 1 for GlobalTheory.OneFormTest.th_gaOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:22.403477+00:00
-- url     : https://prove2.me/submissions/a719c05f-1b85-4e22-b74e-5dc96e9e7d3f

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar
import Theorems.hex_c3.hex_cc.Thm_GlobalTheory_OneFormTest_apply_gaOp
import Theorems.hex_fd.hex_6e.Thm_GlobalTheory_OneFormTest_sum_gE_eq
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_OneFormTest_isTranslate_jX
import Theorems.hex_6f.hex_77.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TranslateRepresentations_GEquiv_th_of_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.BasicNotions Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.OneFormTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.OneFormTest
theorem _root_.solution (hC : R.Char F) (hG : GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.GEquiv R) (t : T) (x : (A.MtildeCSD t).Forms) :
    R.Th t (R.jX t ((A.MtildeCSD t).gaOp (A.leftGroupActionRight t) (goodAt A.X ⊥ 1) x)) = R.Th t (R.jX t x) :=
  apply_gaOp (S := A.MtildeCSD t) (A.leftGroupActionRight t) R.gE (R.jX t) (R.Th t)
    (fun g y => hG.th_of_translate R t (hC.models.HX t).1 g _ _ (isTranslate_jX R hC.grp.red_R hC.models.jX t g y))
    A.X (sum_gE_eq R hC.models.HE hC.models.gE) x
end GlobalTheory.OneFormTest
