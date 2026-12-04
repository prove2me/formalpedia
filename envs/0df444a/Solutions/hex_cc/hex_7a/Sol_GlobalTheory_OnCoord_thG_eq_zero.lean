-- Prove2me | solution 1 for GlobalTheory.OnCoord.thG_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:16:12.444049+00:00
-- url     : https://prove2.me/submissions/2989592f-47f8-434a-863d-5b9ad74ae4ff

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_f0.hex_93.Thm_GlobalTheory_OnCoord_cx_eq_zero
import Theorems.hex_8e.hex_37.Thm_GlobalTheory_OnCoord_inner_jV
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.OnCoord
theorem _root_.solution (hM : R.IsModels) (hZ : R.LRatZ F) (i : Fin D.R.m) (t : T0) (f : (A.MtCSD i t).Forms)
    (hf : ∀ z : (A.MtCSD i t).Forms, z ∈ liftSub R F i t → (A.MtCSD i t).csum z.1 f.1 = 0) :
    R.thG i t (jVx R i t f) = 0 :=
  cx_eq_zero (R.toCx F) hZ i t f fun z hz =>
    (congrArg (cj (twAt D.what₂.embLL A.v0)) ((inner_jV hM i t z f).trans
      ((congrArg D.what₂.embLL (hf z hz)).trans (map_zero _)))).trans (map_zero _)
end GlobalTheory.OnCoord
