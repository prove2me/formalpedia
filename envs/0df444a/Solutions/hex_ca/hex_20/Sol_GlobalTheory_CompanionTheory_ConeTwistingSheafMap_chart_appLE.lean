-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTwistingSheafMap.chart_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:16:23.663604+00:00
-- url     : https://prove2.me/submissions/18fde447-9fc6-402c-aa79-7ba30d76ac58

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_30.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_appLE___top_9bf225159bfe
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.ConeTwistingSheafMap
theorem _root_.solution (j : Fin (N + 1)) (y : ChartR R N j) (e) :
    ((chart R N j).appLE (GlobalTheory.ProjSpace.chart R N j) ⊤ e).hom
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)).hom y) =
      (Scheme.ΓSpecIso (CommRingCat.of (ChartR R N j))).inv.hom y := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  let B := Proj.basicOpenToSpec 𝒜 (MvPolynomial.X j)
  have hiso : IsIso B := (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j) (X_mem R N j) one_pos).isIso_hom
  have hinj : Function.Injective B.appTop.hom :=
    (ConcreteCategory.bijective_of_isIso B.appTop).1
  apply hinj
  have hB := congr($(Proj.basicOpenToSpec_app_top 𝒜 (MvPolynomial.X j)) ((Scheme.ΓSpecIso _).inv y))
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hB
  have hc : B ≫ chart R N j = (GlobalTheory.ProjSpace.chart R N j).ι := by
    change (Proj.basicOpenIsoSpec 𝒜 _ (X_mem R N j) one_pos).hom ≫
      (Proj.basicOpenIsoSpec 𝒜 _ (X_mem R N j) one_pos).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  have h1 : ∀ t, B.appTop.hom (((chart R N j).appLE (GlobalTheory.ProjSpace.chart R N j) ⊤ e).hom t) =
      ((GlobalTheory.ProjSpace.chart R N j).topIso.inv).hom t := by
    intro t
    have h2 := Scheme.Hom.appLE_comp_appLE B (chart R N j) (GlobalTheory.ProjSpace.chart R N j) ⊤ ⊤ e le_top
    have h3 : B.appTop = B.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE ..
    rw [h3, ← CommRingCat.comp_apply, h2]
    exact congrArg (fun φ => φ.hom t) (appLE_ι_top hc _)
  rw [h1]
  exact hB.symm
end GlobalTheory.CompanionTheory.ConeTwistingSheafMap
