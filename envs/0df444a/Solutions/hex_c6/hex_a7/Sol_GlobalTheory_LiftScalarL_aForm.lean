-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.aForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:41.117657+00:00
-- url     : https://prove2.me/submissions/9a41248b-9f82-4e0e-a3b3-5c131741c2b9

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimeToHostCore
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_LiftScalarL_exists_lift_core
import Theorems.hex_58.hex_2f.Thm_GlobalTheory_LiftScalarL_adjoint_eH
import Theorems.hex_b6.hex_56.Thm_GlobalTheory_LiftScalarL_Wcc_spec
import Theorems.hex_bb.hex_a2.Thm_GlobalTheory_LiftScalarL_proj_scalar
import Theorems.hex_a0.hex_51.Thm_GlobalTheory_LiftScalarL_thG_eq
import Theorems.hex_51.hex_30.Thm_GlobalTheory_LiftScalarL_scalar_base
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.LiftScalarL
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), SourceLevelLawC R F → InnerProductFormulaC R F → FockCoefficientC R F → FiniteZetaL R F → LevelIndexNormC R F → RealLowestKTypeCoeffSquareIntegrable R → Given R F → D.host.ccK = ⊤ → ∀ SF, GlobalTheory.Hk3.IsSF R SF → AForm R SF := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hS hI hFo hZ hL hδ hG hc SF hSF
  have h := hG.core
  refine (scalar_base R hS hI hFo hZ hL hδ h hc).elim fun a ha => ⟨a, ha.1, fun i t c hne => ?_⟩
  refine (exists_lift_core R h i t).elim fun th hth => ?_
  have hle : GlobalTheory.Hk3.Wcc R SF i c ≤ typePart R i (sg0 D A) t R.triv c := fun x hx => (Wcc_spec R h.models hSF i t c hx).1
  refine (ha.2 i t th hth c fun h0 => hne (le_bot_iff.1 (hle.trans h0.le))).elim fun z hz => ⟨z, hz.1, fun x hx => ?_⟩
  exact proj_scalar th _ _ (adjoint_eH R h.models hG.irr i) (thG_eq R h i t th hth) (Wcc_spec R h.models hSF i t c hx).2
    (hz.2 x (hle hx))
end GlobalTheory.LiftScalarL
