-- Prove2me | solution 1 for GlobalTheory.InvFieldBasis.existsUnique_coeff_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:59:28.568985+00:00
-- url     : https://prove2.me/submissions/2c3c9387-a379-4770-8a78-d2fc7ddb9e3a

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_8b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PreimageTranslate
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Theorems.hex_d9.hex_66.Thm_GlobalTheory_InvFieldBasis_exists_dualHom
import Theorems.hex_43.hex_a4.Thm_GlobalTheory_InvFieldBasis_dual_eq_iff
import Theorems.hex_52.hex_d5.Thm_GlobalTheory_InvFieldBasis_evalPt_comp
import Theorems.hex_f3.hex_8d.Thm_GlobalTheory_InvFieldBasis_evalPt_congr
import Theorems.hex_d9.hex_7d.Thm_GlobalTheory_InvFieldBasis_evalPt_expPt
import Theorems.hex_40.hex_42.Thm_GlobalTheory_InvFieldBasis_existsUnique_expPt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_c6.Thm_GlobalTheory_TangentOrigin_eq_spMap_of_evalPt
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_TangentOrigin_exists_evalPt_eq
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
noncomputable section
open GlobalTheory GlobalTheory.InvFieldBasis
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C] {B : Type} [CommRing B] [Algebra K B]
namespace GlobalTheory.InvFieldBasis
theorem _root_.solution [Smooth G.hom] {v : Fin n → (epsR K ⟶ G)} (hv : IsLieBasis v)
    {dd : Fin n → ∀ O : G.left.Opens, Γ(G.left, O) → Γ(G.left, O)} (hd : ∀ i, IsInvDer (v i) (dd i))
    {R : Type} [CommRing R] (x₀ : R →+* K) {X : Scheme.{0}} (p : X ⟶ Sp R) (m : G.left ⟶ X)
    (H : IsPullback m G.hom p (spMap x₀)) (y : sp (R₀ := K) C ⟶ G) {W : X.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ y.left ⁻¹ᵁ (m ⁻¹ᵁ W)) (δ : Γ(X, W) → C) (hadd : ∀ f f', δ (f + f') = δ f + δ f')
    (hmul : ∀ f f', δ (f * f') = evalPt y.left _ h ((m.app W).hom f) * δ f' +
      evalPt y.left _ h ((m.app W).hom f') * δ f)
    (hbase : ∀ r, δ (constFn p W r) = 0) :
    ∃! c : Fin n → C, ∀ f, δ f = ∑ a, c a * evalPt y.left _ h (dd a _ ((m.app W).hom f)) := by
  classical
  have hT : ∀ i, IsTangent (v i) := hv.1
  obtain ⟨ψ, hψ⟩ := exists_dualHom ((evalPt y.left _ h).comp (m.app W).hom) δ hadd hmul
  obtain ⟨x', hx', hx'ψ⟩ := exists_evalPt_eq hW ψ
  have h2 : ⊤ ≤ (y.left ≫ m) ⁻¹ᵁ W := h
  have hym : y.left ≫ m ≫ p = spMap ((algebraMap K C).comp x₀) := by
    rw [H.w, ← Category.assoc, Over.w y, spMap_comp]
    rfl
  have hbase' : ∀ r, evalPt (x' ≫ p) ⊤ le_rfl ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
      ((algebraMap K (DualNumber C)).comp x₀) r := by
    intro r
    rw [← evalPt_constFn p x' W hx' r, hx'ψ, hψ, hbase r, RingHom.comp_apply,
      ← evalPt_comp y.left m W (y.left ≫ m) rfl h h2, evalPt_constFn p (y.left ≫ m) W h2 r]
    have h3 : evalPt ((y.left ≫ m) ≫ p) ⊤ le_rfl ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
        algebraMap K C (x₀ r) := by
      rw [Category.assoc, hym, evalPt_spMap]
      rfl
    rw [h3, TrivSqZeroExt.inr_zero, add_zero]
    rfl
  have hsq : x' ≫ p = (sp (R₀ := K) (DualNumber C)).hom ≫ spMap x₀ := by
    rw [eq_spMap_of_evalPt _ _ hbase', spMap_comp]
    rfl
  let wL : Sp (DualNumber C) ⟶ G.left := H.lift x' (sp (R₀ := K) (DualNumber C)).hom hsq
  have hwLm : wL ≫ m = x' := H.lift_fst _ _ _
  let wO : sp (R₀ := K) (DualNumber C) ⟶ G := Over.homMk wL (H.lift_snd _ _ _)
  let z : sp (R₀ := K) (DualNumber C) ⟶ G := Chart.spMap (TrivSqZeroExt.inlAlgHom K C C) ≫ y
  have top_rw : ∀ {A B : Scheme.{0}} (a : A ⟶ B) {U : B.Opens}, ⊤ ≤ U → ⊤ ≤ a ⁻¹ᵁ U := by
    intro A B a U hU
    rw [top_le_iff] at hU ⊢
    rw [hU]
    simp
  have hz : ⊤ ≤ z.left ⁻¹ᵁ (m ⁻¹ᵁ W) := top_rw (Chart.spMap (TrivSqZeroExt.inlAlgHom K C C)).left h
  have hzl : ∀ g, evalPt z.left (m ⁻¹ᵁ W) hz g = inl (evalPt y.left (m ⁻¹ᵁ W) h g) := fun g =>
    evalPt_spMap_comp (TrivSqZeroExt.inlAlgHom K C C).toRingHom y.left _ h hz g
  have key : ∀ c' : Fin n → C, ∃ hk : ⊤ ≤ ((expPt v (fun i => (inr (c' i) : DualNumber C))
      (fun _ => TrivSqZeroExt.inr_mul_inr _ _ _) * z).left ≫ m) ⁻¹ᵁ W, ∀ f,
      evalPt _ W hk f = inl (evalPt y.left _ h ((m.app W).hom f)) +
        ∑ i, inr (c' i) * inl (evalPt y.left _ h (dd i _ ((m.app W).hom f))) := by
    intro c'
    obtain ⟨h', hf⟩ := evalPt_expPt hT hd (fun i => (inr (c' i) : DualNumber C))
      (fun _ _ => TrivSqZeroExt.inr_mul_inr _ _ _) z (m ⁻¹ᵁ W) hz
    refine ⟨h', fun f => ?_⟩
    refine (evalPt_comp _ m W _ rfl h' h' f).trans ?_
    rw [hf, hzl]
    simp only [hzl]
  have hs_y : Chart.spMap ((fstD C).restrictScalars K) ≫ wO = y := by
    apply Over.OverMorphism.ext
    apply H.hom_ext
    · change (Chart.spMap ((fstD C).restrictScalars K)).left ≫ wL ≫ m = y.left ≫ m
      rw [hwLm]
      have hh : ⊤ ≤ ((Chart.spMap ((fstD C).restrictScalars K)).left ≫ x') ⁻¹ᵁ W :=
        top_rw (Chart.spMap ((fstD C).restrictScalars K)).left hx'
      refine ext_evalPt hW hh h2 (RingHom.ext fun f => ?_)
      refine (evalPt_spMap_comp ((fstD C).restrictScalars K).toRingHom x' W hx' hh f).trans ?_
      rw [hx'ψ, hψ, evalPt_comp y.left m W _ rfl h h2 f]
      simp [fstD]
    · change (Chart.spMap ((fstD C).restrictScalars K)).left ≫ wL ≫ G.hom = y.left ≫ G.hom
      rw [H.lift_snd, Over.w, Over.w]
  have hs_z : Chart.spMap ((fstD C).restrictScalars K) ≫ z = y := by
    have e1 : Chart.spMap ((fstD C).restrictScalars K) ≫ Chart.spMap (TrivSqZeroExt.inlAlgHom K C C) = 𝟙 _ := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left]
      change spMap _ ≫ spMap _ = 𝟙 _
      rw [← spMap_comp]
      have e2 : ((fstD C).restrictScalars K).toRingHom.comp (TrivSqZeroExt.inlAlgHom K C C).toRingHom =
          RingHom.id C := RingHom.ext fun _ => rfl
      rw [e2]
      simp [spMap]
    rw [← Category.assoc, e1, Category.id_comp]
  have hw : Chart.spMap ((fstD C).restrictScalars K) ≫ (wO * z⁻¹) = 1 := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, hs_y, hs_z, mul_inv_cancel]
  obtain ⟨c, hc, huniq⟩ := existsUnique_expPt hv (wO * z⁻¹) hw
  have hwO : wO = expPt v (fun i => (inr (c i) : DualNumber C)) (fun _ => TrivSqZeroExt.inr_mul_inr _ _ _) * z := by
    rw [← hc, inv_mul_cancel_right]
  have hiff : ∀ c' : Fin n → C, (∀ f, δ f = ∑ a, c' a * evalPt y.left _ h (dd a _ ((m.app W).hom f))) ↔
      (expPt v (fun i => (inr (c' i) : DualNumber C)) (fun _ => TrivSqZeroExt.inr_mul_inr _ _ _) * z).left ≫ m = x' := by
    intro c'
    obtain ⟨hk, hkf⟩ := key c'
    constructor
    · intro hc'
      refine ext_evalPt hW hk hx' (RingHom.ext fun f => ?_)
      rw [hkf, hx'ψ, hψ, RingHom.comp_apply]
      exact ((dual_eq_iff _ _ _ _).mpr (hc' f)).symm
    · intro he f
      have e1 := evalPt_congr he W hk hx' f
      rw [hkf, hx'ψ, hψ, RingHom.comp_apply] at e1
      exact (dual_eq_iff _ _ _ _).mp e1.symm
  refine ⟨c, (hiff c).mpr ?_, fun c' hc' => ?_⟩
  · rw [← hwO]
    exact hwLm
  · have e := (hiff c').mp hc'
    apply huniq
    have e3 : expPt v (fun i => (inr (c' i) : DualNumber C)) (fun _ => TrivSqZeroExt.inr_mul_inr _ _ _) * z = wO := by
      apply Over.OverMorphism.ext
      apply H.hom_ext
      · rw [e]
        exact hwLm.symm
      · rw [Over.w, Over.w]
    rw [← e3, mul_inv_cancel_right]
end GlobalTheory.InvFieldBasis
