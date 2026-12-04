-- Prove2me | solution 1 for GlobalTheory.OntoChain.thetaOp_srcGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:29.010488+00:00
-- url     : https://prove2.me/submissions/a0a3401c-975e-4f6e-9863-01d0a3236a35

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_3d.hex_1b.Thm_GlobalTheory_OntoChain_lPr_mul_lvlOp
import Theorems.hex_a1.hex_3b.Thm_GlobalTheory_OntoChain_blockHyp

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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (hOk : A.fam.Ok s) (j : Fin D.R.m) (t : T) :
    thetaOp R F j t ∘ₗ srcGood F j t = thetaOp R F j t := by
  have h := lPr_mul_lvlOp (Z := liftSub R F j t) (blockHyp (F := F) hOk j t)
  unfold thetaOp srcGood
  rw [LinearMap.comp_assoc, ← Matrix.mulVecLin_mul, Matrix.mul_assoc]
  exact congrArg (fun M => coordMap R F j ∘ₗ (thetaMat R F j t * M).mulVecLin) h
end GlobalTheory.OntoChain
