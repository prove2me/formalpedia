-- Prove2me | solution 1 for GlobalTheory.GtDescent.exists_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:13.104881+00:00
-- url     : https://prove2.me/submissions/6093844b-34d0-4ea1-9b32-2980228fb525

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
import Theorems.hex_c0.hex_8e.Thm_GlobalTheory_GtDescent_corr_of_inj
import Theorems.hex_82.hex_27.Thm_GlobalTheory_GtDescent_prod_gtT
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_FormalPoint_val_s_add
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}
namespace GlobalTheory.GtDescent
theorem _root_.solution (ρ : T' ⟶ T) (hi : Function.Injective ρ.left.appTop.hom) (ξ' : GtPt D T') (b : T ⟶ D.P.A)
    (hb : ρ ≫ b = ξ'.b) (S : Set D.X) (hS : AddSubmonoid.closure S = ⊤)
    (h : ∀ χ ∈ S, ∃ s : LB.Gen (LB.LinComb D.P.L (DegPre.gtφT D T b χ) DegPre.gtε), s.IsGen ∧
      ∀ z J, Good D.P.L z J → val s ρ.left z J = val (ξ'.s χ) (𝟙 _) z J) :
    ∃ ξ : GtPt D T, ξ.b = b ∧ ∀ χ z J, Good D.P.L z J → val (ξ.s χ) ρ.left z J = val (ξ'.s χ) (𝟙 _) z J := by
  have one : (LB.oneGen D.P.L (Y := T.left)).IsGen := fun i j =>
    (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
  have F0 : FormEq (PEmpty.elim : PEmpty → (T.left ⟶ D.P.A.left)) PEmpty.elim (DegPre.gtφT D T b 0) DegPre.gtε :=
    fun U _ h => by rw [prod_gtT, cPoint_zero, _root_.one_mul]; simp
  have cg : ∀ χ χ' : D.X, (DegPre.cubAtT D T (cP D T χ) (cP D T χ') b).IsGen := fun χ χ' =>
    pullGen_isGen _ _ _ _ D.cub.isGen _
  have vm : ∀ χ χ' z J, Good D.P.L z J → val (ξ'.s (χ + χ')) (𝟙 _) z J *
      val (DegPre.cubAtT D T (cP D T χ) (cP D T χ') b) ρ.left z J =
        val (ξ'.s χ) (𝟙 _) z J * val (ξ'.s χ') (𝟙 _) z J := fun χ χ' z J hJ => by
    have e := FormalPoint.val_s_add ξ' (𝟙 T') hJ χ χ'
    have e' := val_cub D.cub ρ hJ (cP D T χ) (cP D T χ') b
    rw [comp_cP, comp_cP, hb] at e'
    rw [Category.id_comp] at e
    exact (congrArg₂ (· * ·) rfl e').trans e
  have all : ∀ χ, ∃ s : LB.Gen (LB.LinComb D.P.L (DegPre.gtφT D T b χ) DegPre.gtε), s.IsGen ∧
      ∀ z J, Good D.P.L z J → val s ρ.left z J = val (ξ'.s χ) (𝟙 _) z J := fun χ => by
    have hχ : χ ∈ AddSubmonoid.closure S := hS ▸ AddSubmonoid.mem_top χ
    induction hχ using AddSubmonoid.closure_induction with
    | mem χ hχ => exact h χ hχ
    | zero =>
      obtain ⟨s, hs, hv⟩ := exists_gen D.P.isLB F0 _ one
      exact ⟨s, hs, fun z J hJ => (hv _ _ z J hJ).trans ((val_one _).trans
        ((val_corr hJ ξ'.s_zero _).trans (val_one _)).symm)⟩
    | add χ χ' _ _ h₁ h₂ =>
      obtain ⟨s₁, g₁, v₁⟩ := h₁
      obtain ⟨s₂, g₂, v₂⟩ := h₂
      obtain ⟨s, hs, hv⟩ := exists_gen D.P.isLB (φ' := DegPre.gtφT D T b (χ + χ')) (ε' := DegPre.gtε) (fun U _ h => by
          refine (prod_sum₂ (K := Fin 4 ⊕ Fin 4) (K' := thK) (U := U) _
            (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (prod_gtT b χ h) (prod_gtT b χ' h))
            (prod_neg _ _ (prod_cub (cP D _ χ) (cP D _ χ') b h))).trans ?_
          rw [prod_gtT, cPoint_add]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_inv]
          abel)
        (LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ s₁ s₂)
          (LB.invGen D.P.L _ _ (DegPre.cubAtT D T (cP D T χ) (cP D T χ') b)))
        (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ g₁ g₂) (invGen_isGen _ _ _ _ (cg χ χ')))
      refine ⟨s, hs, fun z J hJ => (hv _ _ z J hJ).trans ?_⟩
      refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
        ((congrArg₂ (· * ·) (v₁ z J hJ) (v₂ z J hJ)).trans (vm χ χ' z J hJ).symm)) (val_inv _ _))).trans ?_
      exact mul_inv_cancel_right _ _
  choose s hs hv using all
  refine ⟨⟨b, s, hs, corr_of_inj D.P.isLB F0 (hs 0) one ρ.left hi fun z J hJ => ?_,
    fun χ χ' => corr_of_inj D.P.isLB (fun U _ h => ?_) (mulGen_isGen _ _ _ _ _ _ _ (hs _) (cg χ χ'))
      (mulGen_isGen _ _ _ _ _ _ _ (hs _) (hs _)) ρ.left hi fun z J hJ => ?_⟩, rfl, hv⟩
  · exact (hv 0 z J hJ).trans (((val_corr hJ ξ'.s_zero _).trans (val_one _)).trans (val_one _).symm)
  · refine (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (prod_gtT b χ h) (prod_gtT b χ' h)).trans
      (Eq.trans ?_ (prod_sum₂ (K := Fin 4) (K' := thK) (U := U) _ (prod_gtT b (χ + χ') h)
        (prod_cub (cP D _ χ) (cP D _ χ') b h)).symm)
    rw [cPoint_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · exact (val_mul hJ _ _ _).trans (((congrArg₂ (· * ·) (hv _ z J hJ) rfl).trans ((vm χ χ' z J hJ).trans
      (congrArg₂ (· * ·) (hv _ z J hJ) (hv _ z J hJ)).symm)).trans (val_mul hJ _ _ _).symm)
end GlobalTheory.GtDescent
