-- Prove2me | solution 1 for GlobalTheory.PowerPullback.forward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:14.464792+00:00
-- url     : https://prove2.me/submissions/9e83eb4f-d0a1-491e-8b0a-80a5d92c72b3

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Theorems.hex_9a.hex_f1.Thm_GlobalTheory_PowerPullback_isPullback_of
import Theorems.hex_a8.hex_2c.Thm_GlobalTheory_PowerPullback_pow_ext
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_PowerPullback_pow_exists
import Theorems.hex_31.hex_22.Thm_GlobalTheory_PowerPullback_lift_square
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.PowerPullback
section
variable {S : Scheme.{0}} {A C : Over S} {I : Type} {pr : I → (A ⟶ C)}
  (hU : ∀ (T : Over S) (y : I → (T ⟶ C)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u)
include hU
end
private theorem exists_monoidHom_points_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G] {f : S' ⟶ S}
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) (T : Over S') :
    ∃ M : (T ⟶ G') →* (Over.mk (T.hom ≫ f) ⟶ G), ∀ x, (M x).left = x.left ≫ φ := by
  refine ⟨MonoidHom.mk' (fun x => (Over.homMk (x.left ≫ φ)
    (by rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w]; rfl) : Over.mk (T.hom ≫ f) ⟶ G))
    (fun x y => ?_), fun x => rfl⟩
  apply Over.OverMorphism.ext
  exact (hφ.2 T x y _ _ rfl rfl).symm
private theorem exists_monoidHom_precomp {S : Scheme.{0}} {X Y G : Over S} [GrpObj G] (h : X ⟶ Y) :
    ∃ N : (Y ⟶ G) →* (X ⟶ G), ∀ g, N g = h ≫ g :=
  ⟨MonoidHom.mk' (fun g => h ≫ g) (fun a b => MonObj.comp_mul h a b), fun _ => rfl⟩
end GlobalTheory.PowerPullback
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback
open GlobalTheory.CechPic
namespace GlobalTheory.PowerPullback
theorem _root_.solution {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type} {a : J → Matrix (Fin 8) (Fin 8) ℤ}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))} {k : ℕ} {o : Type} [CommRing o] {b : TBase o k}
    {S S' : Scheme.{0}} {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {c : SiegPre h k (b.ζ : o) s} {c' : SiegPre h k (b.ζ : o) s'}
    {t : TObj g k J b s} {t' : TObj g k J b s'} {f : S' ⟶ S} (H : IsSharp W a bas t c) (H' : IsSharp W a bas t' c')
    (hpb : SiegPB c' c f) : TMap t' t f := by
  obtain ⟨pr, hpr, hU, hL, hact, hpt⟩ := H
  obtain ⟨pr', hpr', hU', hL', hact', hpt'⟩ := H'
  obtain ⟨φ, φ₂, hφ, hsq, hP, hlev⟩ := hpb
  have hw : φ ≫ c.A.hom = c'.A.hom ≫ f := hφ.1.w
  have hb : ∀ X : Scheme.{0}, (Out.baseOver X).hom = 𝟙 X := fun _ => rfl
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := pow_exists hU (t'.A.hom ≫ f) (fun u => (pr' u).left ≫ φ)
    (fun u => by rw [Category.assoc, hw, ← Category.assoc, Over.w])
  obtain ⟨M, hM⟩ := exists_monoidHom_points_of_isGrpPullback hφ t'.A
  let Φt : Over.mk (t'.A.hom ≫ f) ⟶ t.A := Over.homMk Φ (by rw [hΦ₁]; rfl)
  obtain ⟨N, hN⟩ := exists_monoidHom_precomp (G := c.A) Φt
  have hMN : ∀ u, M (pr' u) = Φt ≫ pr u := fun u => by
    apply Over.OverMorphism.ext
    rw [hM, Over.comp_left]
    exact (hΦ₂ u).symm
  refine ⟨Φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isPullback_of hΦ₁ (fun T a b hab => ?_) (fun T l l' h1 h2 => ?_)
    · obtain ⟨l, hl₁, hl₂⟩ := pow_exists hU' b (fun u => hφ.1.lift (a ≫ (pr u).left) b
        (by rw [Category.assoc, Over.w]; exact hab)) (fun u => IsPullback.lift_snd _ _ _ _)
      refine ⟨l, pow_ext hU _ _ ?_ (fun u => ?_), hl₁⟩
      · rw [Category.assoc, hΦ₁, ← Category.assoc, hl₁, hab]
      · rw [Category.assoc, hΦ₂, ← Category.assoc, hl₂ u, IsPullback.lift_fst]
    · refine pow_ext hU' l l' h2 (fun u => hφ.1.hom_ext ?_ ?_)
      · simp only [Category.assoc, ← hΦ₂]
        simp only [← Category.assoc, h1]
      · simp only [Category.assoc, Over.w]
        exact h2
  · intro T x y x₀ y₀ hx hy
    refine pow_ext hU _ _ ?_ (fun u => ?_)
    · simp only [Over.w, Category.assoc, hΦ₁, Over.w_assoc, Over.mk_hom]
    · have := hpr u
      have := hpr' u
      have hx' : (x₀ ≫ pr u).left = (x ≫ pr' u).left ≫ φ := by
        rw [Over.comp_left, hx, Over.comp_left, Category.assoc, Category.assoc, hΦ₂]
      have hy' : (y₀ ≫ pr u).left = (y ≫ pr' u).left ≫ φ := by
        rw [Over.comp_left, hy, Over.comp_left, Category.assoc, Category.assoc, hΦ₂]
      calc (x₀ * y₀).left ≫ (pr u).left = ((x₀ * y₀) ≫ pr u).left := by rw [Over.comp_left]
        _ = ((x₀ ≫ pr u) * (y₀ ≫ pr u)).left := by rw [MonObj.mul_comp]
        _ = ((x ≫ pr' u) * (y ≫ pr' u)).left ≫ φ := hφ.2 T _ _ _ _ hx' hy'
        _ = ((x * y) ≫ pr' u).left ≫ φ := by rw [MonObj.mul_comp]
        _ = ((x * y).left ≫ Φ) ≫ (pr u).left := by rw [Over.comp_left, Category.assoc, Category.assoc, hΦ₂]
  · have hLt' := (cls_eq_iff t'.isLB (LB.isLB_linComb c'.isLB _ _)).2 hL'
    have hLt := (cls_eq_iff t.isLB (LB.isLB_linComb c.isLB _ _)).2 hL
    have hPc := (cls_eq_iff c'.isLB (pull_isLB c.isLB φ₂)).2 hP
    rw [cls_pull c.isLB] at hPc
    refine (cls_eq_iff t'.isLB (pull_isLB t.isLB Φ)).1 ?_
    rw [cls_pull t.isLB, hLt', hLt, cls_linComb c'.isLB, cls_linComb c.isLB, map_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [map_zsmul, hPc, ← pull_comp, ← pull_comp, lift_square hsq Φ (hΦ₂ uv.1).symm (hΦ₂ uv.2).symm]
  · intro i
    refine pow_ext hU _ _ ?_ (fun u => ?_)
    · rw [Category.assoc, hΦ₁, ← Category.assoc, Over.w, Category.assoc, Over.w]
      exact (Category.id_comp f).trans (Category.comp_id f).symm
    · rw [Category.assoc, hΦ₂, ← Category.assoc, ← Over.comp_left, hpt' i u, hlev, Category.assoc,
        ← Over.comp_left, hpt i u]
  · intro j
    refine pow_ext hU _ _ ?_ (fun u => ?_)
    · simp only [Category.assoc, hΦ₁, Over.w_assoc, Over.w]
    · have e1 : ((t'.act j).left ≫ Φ) ≫ (pr u).left = (M (t'.act j ≫ pr' u)).left := by
        rw [hM, Category.assoc, hΦ₂, ← Category.assoc, ← Over.comp_left]
      have e2 : (Φ ≫ (t.act j).left) ≫ (pr u).left = (Φt ≫ (t.act j ≫ pr u)).left := by
        simp [Φt]
      rw [e1, e2]
      suffices e : M (t'.act j ≫ pr' u) = Φt ≫ (t.act j ≫ pr u) by rw [e]
      rw [← hN, hact', hact, List.prod_ofFn, List.prod_ofFn, map_prod, map_prod]
      simp only [map_zpow]
      simp only [hMN, hN]
end GlobalTheory.PowerPullback
