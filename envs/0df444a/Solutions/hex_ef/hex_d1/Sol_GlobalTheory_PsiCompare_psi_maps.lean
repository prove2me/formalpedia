-- Prove2me | solution 1 for GlobalTheory.PsiCompare.psi_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:57.087185+00:00
-- url     : https://prove2.me/submissions/7455c3a2-ba27-4f8f-ae14-6a84a77dd817

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_f7.hex_89.Thm_GlobalTheory_PsiCompare_prod_famB
import Theorems.hex_18.hex_a0.Thm_GlobalTheory_PsiCompare_cP_comp
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_PsiCompare_zF_fst
import Theorems.hex_11.hex_31.Thm_GlobalTheory_PsiCompare_unit_cancel
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_52.hex_05.Thm_GlobalTheory_RigidIsoCube_pmaps_of_section
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_fst
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_50.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_unit_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PsiCompare
theorem _root_.solution {D D' : DegPre R} (Φ : D'.P.A ⟶ D.P.A) [IsMonHom Φ] (w : LB.Iso D'.P.L (D.P.L.pull Φ.left))
    (hw : w.IsGen)
    (hrig : PMaps w (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => eSec D.P.A) (fun _ => 1) D'.rig D.rig (𝟙 _))
    (xe : D'.X ≃+ D.X) (hc : ∀ x, D'.c x ≫ Φ = D.c (xe x)) (f : ∀ α, D.SecB 1 α) (f' : ∀ α, D'.SecB 1 α)
    (hf : ∀ (x : D'.X) (Z : Scheme.{0}) (r : Z ⟶ D'.P.A.left) (z : Z) (J) (J'), Good D.P.L z J → Good D'.P.L z J' →
      sval (f (xe x)) (r ≫ Φ.left) z J =
        (∏ κ, ExpTrans.om w z J J' (r ≫ D'.famφB x κ) ^ DegPre.famε 1 κ).val * sval (f' x) r z J')
    (h : LevelOneEq D f) (h' : LevelOneEq D' f') (hne : ¬ ∀ mu j, (f' mu).f j = 0) (x : D'.X) :
    PMaps w (K := PUnit) (fun _ => D'.xK x) (fun _ => D.xK (xe x)) (fun _ => -1) (D'.psi x) (D.psi (xe x)) (𝟙 _) := by
  have hL := D.P.isLB
  have hL' := D'.P.isLB
  have pg := (isGen_iff w).1 hw
  have := D'.P.isAb.smooth
  have := D'.P.isAb.geomConnected
  have : IsIntegral (DegPre.BF D' (FractionRing R)).left :=
    (geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres D'.P.A.hom).geometrically_isIntegral
      (TF (R := R) (FractionRing R)).hom _ _ (IsPullback.of_hasPullback _ D'.P.A.hom).flip
  have hx : D'.xK x ≫ Φ.left = D.xK (xe x) := congrArg (fun q => q.left) (cP_comp Φ (hc x) (TK R))
  let T := DegPre.BF D' (FractionRing R)
  let κ : T ⟶ TF (R := R) (FractionRing R) := fst _ _
  let π : T.left ⟶ (TK R).left := κ.left ≫ jFK (R := R) (FractionRing R)
  have key : ∀ (z : T.left) J J', Good D.P.L z J → Good D'.P.L z J' →
      val (D.psi (xe x)) π z J = (ExpTrans.om w z J J' (π ≫ D'.xK x))⁻¹ * val (D'.psi x) π z J' := by
    intro z J J' hJ hJ'
    let y : T ⟶ D'.P.A := DegPre.prB D' (FractionRing R) * (cP D' T x)⁻¹
    have hy : y * cP D' T x = DegPre.prB D' (FractionRing R) := inv_mul_cancel_right _ _
    have hyΦ : (y ≫ Φ) * cP D T (xe x) = DegPre.prB D' (FractionRing R) ≫ Φ := by
      rw [← cP_comp Φ (hc x), ← MonObj.mul_comp, hy]
    have e₁ := h (xe x) (xe 0) (map_zero xe) T κ (y ≫ Φ) z J hJ
    have e₂ := h' x 0 rfl T κ y z J' hJ'
    have e₃ := hf x _ y.left z J J' hJ hJ'
    have e₄ := hf 0 _ (DegPre.prB D' (FractionRing R)).left z J J' hJ hJ'
    rw [prod_famB, hy] at e₃
    rw [prod_famB, cPoint_zero, _root_.mul_one, inv_mul_cancel_right] at e₄
    rw [hy] at e₂
    rw [hyΦ] at e₁
    have e₅ : val D.rig T.hom z J = ExpTrans.om w z J J' (1 : T ⟶ D'.P.A).left * val D'.rig T.hom z J' := by
      have o' : T.hom ≫ eSec D'.P.A = (1 : T ⟶ D'.P.A).left := rfl
      have o : (T.hom ≫ eSec D'.P.A) ≫ Φ.left = T.hom ≫ eSec D.P.A :=
        congrArg (fun q : T ⟶ D.P.A => q.left) (MonObj.one_comp Φ)
      have := hrig _ T.hom z (fun _ => J ((T.hom ≫ eSec D'.P.A) ≫ Φ.left)) (fun _ => J' (T.hom ≫ eSec D'.P.A))
        (fun _ => hJ ((T.hom ≫ eSec D'.P.A) ≫ Φ.left)) (fun _ => hJ' (T.hom ≫ eSec D'.P.A))
      rw [Fintype.prod_unique, zpow_one] at this
      refine Eq.trans ?_ this
      refine (val_of D.rig T.hom z J (fun _ => J ((T.hom ≫ eSec D'.P.A) ≫ Φ.left)) fun _ => congrArg J o.symm).trans ?_
      exact congrArg (fun q => gm q z _ _) (Category.comp_id _).symm
    have e₆ : π ≫ D'.xK x = (cP D' T x).left := by
      let k : T ⟶ TK R := Over.homMk π ((Category.assoc _ _ _).trans (Over.w κ))
      exact congrArg (fun q => q.left) (comp_cP D' k x)
    have ne : sval (f' 0) (DegPre.prB D' (FractionRing R)).left z J' ≠ 0 := fun e => hne (h'.eq_zero z hJ' e)
    have e₇ := e₃.symm.trans (e₁.trans (congrArg₂ (· * ·) e₄ rfl))
    rw [e₂, e₅] at e₇
    rw [e₆]
    exact unit_cancel ne e₇
  obtain ⟨t, ht, hv⟩ := exists_up pg hL hL' (φ' := fun _ : PUnit => D'.xK x) (D'.psi x) (D'.psi_gen x)
  have hcorr : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (D.psi (xe x)) π) (LB.pullGen D.P.L _ _ t π) :=
    corr_of_val hL fun z J hJ => by
      choose J' hJ' using fun ψ : T.left ⟶ D'.P.A.left => exists_chart hL' (ψ z)
      rw [val_pull hJ, val_pull hJ, Category.id_comp, key z J J' hJ hJ']
      refine Eq.trans ?_ (hv _ π z _ _ (Good.mem hJ _ π) (Good.mem hJ' _ π)).symm
      rw [pw, Fintype.prod_unique, zpow_neg_one, ExpTrans.om, Category.assoc]; rfl
  have hz : (DegPre.zF D' (FractionRing R)).left ≫ π = 𝟙 (TK R).left := by
    exact zF_fst D'
  refine RigidIsoCube.pmaps_of_section pg hL hL' _ (D'.psi_gen x) _ (D.psi_gen _) (fun _ => hx) (𝟙 _) (𝟙 _)
    (Category.id_comp _) (by rw [Scheme.Hom.id_appTop]; exact Function.surjective_id) fun y J J' hJ hJ' => ?_
  have := val_corr hJ hcorr (DegPre.zF D' (FractionRing R)).left
  rw [val_pull hJ, val_pull hJ, hz] at this
  refine this.trans ((hv _ (𝟙 _) y _ _ (Good.mem hJ _ _) (Good.mem hJ' _ _)).trans ?_)
  refine congrArg₂ (· * ·) ?_ rfl
  rw [pw, Fintype.prod_unique, Fintype.prod_unique, Category.assoc]
end GlobalTheory.PsiCompare
