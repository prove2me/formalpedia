-- Prove2me | solution 2 for GlobalTheory.OneFormTest.principal_of_rowTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:54.902951+00:00
-- url     : https://prove2.me/submissions/86dee794-78e0-4984-bc81-518d35ba52c3

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_OneFormTest_formsTie
import Theorems.hex_c9.hex_33.Thm_GlobalTheory_OneFormTest_throughGood
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_OneFormTest_theta_surjective
import Theorems.hex_9d.hex_90.Thm_GlobalTheory_EquivariantEuclideanComplex_isCoord_base
import Theorems.hex_09.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalRowTestKernel_rowTest_toCx_iff
import Theorems.hex_2a.hex_bd.Thm_GlobalTheory_OneFormTest_bijective_and_ratMu
import Theorems.hex_20.hex_e4.Thm_Reformulated_AutPerF_AinfInv_theta_surjective
import Theorems.hex_52.hex_5b.Thm_Reformulated_AutPerF_Ainf_theta_surjective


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
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hC : R.Char F) (hG : GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.GEquiv R)
    (hT : GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.RowTestAt R F) (hon : ∀ t, Function.Surjective (R.Th t)) :
    (∀ t, Function.Bijective ((R.toCx (GlobalTheory.OneForm.principalFace F)).iC (GlobalTheory.OneForm.principalFace F).cr false t)) ∧
      (R.toCx (GlobalTheory.OneForm.principalFace F)).RATmu (GlobalTheory.OneForm.principalFace F).cr false :=
  bijective_and_ratMu (F := A.fam) (X := R.toCx (GlobalTheory.OneForm.principalFace F)) hOk
    (formsTie R _ hC.models.HX hC.models.jX) (throughGood R F hC hG _)
    ((GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.rowTest_toCx_iff R _).2 ((GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.rowTest_toCx_iff R F).1 (hT hC))) (theta_surjective R _ hon) _ false
    (GlobalTheory.EquivariantEuclideanComplex.isCoord_base A ⊥ 1 F.P1 F.ψ1 F.Dc F.Sp F.Zsc _)
end GlobalTheory.OneFormTest
