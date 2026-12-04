-- Prove2me | solution 1 for GlobalTheory.PsiEvenBox.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:34.488195+00:00
-- url     : https://prove2.me/submissions/97e5f3bb-9cb4-4aac-b2b5-1011cff8edbf

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymBox
import Theorems.hex_b6.hex_84.Thm_GlobalTheory_PsiEvenBox_sym_box
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_43.hex_95.Thm_GlobalTheory_BoxFamily_psi_val
import Theorems.hex_23.hex_97.Thm_GlobalTheory_PsiEvenPull_c_neg
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PsiEvenBox
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily
private theorem mul_mul_eq_mul_mul_mul_inv_mul {G : Type*} [CommGroup G] (a b c s : G) :
    b * c * s = a * (c * (b * a⁻¹ * s)) := by
  rw [← mul_inv_cancel_left a (b * c * s)]
  ac_rfl
end GlobalTheory.PsiEvenBox
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PsiEvenBox
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily
namespace GlobalTheory.PsiEvenBox
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R) (pD : IsPowDeg D' D j), D.PsiEven → D'.PsiEven := by
  intro hG R _ _ j D D' pD hE χ
  refine corr_of_val D'.P.isLB (fun y J' hJ' => ?_)
  obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
  have ha : D'.xK (-χ) = D'.xK χ ≫ (ι[D'.P.A]).left := by
    show ptK (D'.c (-χ)) = ptK (D'.c χ) ≫ (ι[D'.P.A]).left
    rw [GlobalTheory.PsiEvenPull.c_neg]
    unfold ptK
    rw [← Over.comp_left, Category.assoc]
  have hb : ∀ i, D'.xK χ ≫ (pD.pw.pr i).left = D.xK (pD.xe χ i) := by
    intro i
    have h := cPoint_pr pD (TK R) χ i
    unfold cP at h
    show ptK (D'.c χ) ≫ (pD.pw.pr i).left = ptK (D.c (pD.xe χ i))
    unfold ptK
    rw [← Over.comp_left, h]
  have hc : ∀ i, pD.xe (-χ) i = -pD.xe χ i := fun i => by
    rw [map_neg, Pi.neg_apply]
  have h4 : ∀ i, val (D.psi (pD.xe (-χ) i)) (𝟙 _) y J * val D.sym (D'.xK χ ≫ (pD.pw.pr i).left) y J =
      val (D.psi (pD.xe χ i)) (𝟙 _) y J := fun i => by
    have h := val_corr hJ (hE (pD.xe χ i)) (𝟙 _)
    rw [val_mul hJ, val_pull hJ, Category.id_comp] at h
    rw [hc, hb]
    exact h
  have h1 := psi_val pD hJ hJ' χ (𝟙 _)
  have h2 := psi_val pD hJ hJ' (-χ) (𝟙 _)
  have h3 := sym_box hG pD (D'.xK χ) y hJ hJ'
  rw [Category.id_comp, inv_mul_eq_iff_eq_mul] at h1 h2
  rw [ha] at h2
  rw [val_mul hJ', val_pull hJ', Category.id_comp, h1, h2]
  simp only [← h4, Finset.prod_mul_distrib]
  rw [← h3]
  exact mul_mul_eq_mul_mul_mul_inv_mul _ _ _ _
end GlobalTheory.PsiEvenBox
