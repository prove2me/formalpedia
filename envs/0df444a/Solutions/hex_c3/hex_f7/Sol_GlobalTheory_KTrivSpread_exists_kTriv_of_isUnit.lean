-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.exists_kTriv_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:55.36371+00:00
-- url     : https://prove2.me/submissions/a700aba1-8be5-4298-9dd4-37f63622bcd5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBasicOpenKTrivOfFibre
import Theorems.hex_39.hex_62.Thm_GlobalTheory_KTrivSpread_exists_mul_sub_eq_zero
import Theorems.hex_e6.hex_23.Thm_GlobalTheory_KTrivSpread_memKL_push
import Theorems.hex_9d.hex_6d.Thm_GlobalTheory_KTrivSpread_exists_finite_rep
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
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
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_84.hex_fa.Thm_GlobalTheory_lbIso_self
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_55.hex_c2.Thm_GlobalTheory_memKL_of_push
import Theorems.hex_08.hex_19.Thm_GlobalTheory_memKL_one
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.KTrivSpread
namespace GlobalTheory.KTrivSpread
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (L : LB A.left) (K : Type) [Field K] (x : R →+* K) (A₀ : Over (Sp K)) [GrpObj A₀] (φ₀ : A₀.left ⟶ A.left), IsAbelianScheme A → L.IsLB → Out.RelAmple A L → IsGrpPullback A₀ A (spMap x) φ₀ → Out.KTriv A₀ (L.pull φ₀) → ∃ f : R, x f ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R') (A' : Over (Sp R')) [GrpObj A'] (π : A'.left ⟶ A.left), IsUnit (φ f) → IsGrpPullback A' A (spMap φ) π → Out.KTriv A' (L.pull π) := by
  intro R _ _ A _ L K _ x A₀ _ φ₀ hA hL ha h₀ hk
  obtain ⟨Z, i, hi, hfin, hZ⟩ := exists_finite_rep R A L hA hL ha
  have : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  let ε := Z.left.isoSpec
  obtain ⟨e, he⟩ := (hZ (𝟙_ _) 1).1 (memKL_one hL _)
  obtain ⟨α, hα⟩ := Spec.map_surjective (ε.inv ≫ Z.hom)
  obtain ⟨σ, hσ⟩ := Spec.map_surjective (R := Γ(Z.left, ⊤)) (S := CommRingCat.of R) (e.left ≫ ε.hom)
  have hασ : α ≫ σ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hα, hσ, Category.assoc, Iso.hom_inv_id_assoc, Spec.map_id]
    exact Over.w e)
  have hαf : α.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hα]
    infer_instance
  have key : ∀ (C : Type) [CommRing C] (t : Sp C ⟶ Sp R) (z : Over.mk t ⟶ Z) (ψ : Γ(Z.left, ⊤) ⟶ CommRingCat.of C),
      Spec.map ψ = z.left ≫ ε.hom → (z ≫ i = 1 ↔ ψ = σ ≫ α ≫ ψ) := by
    intro C _ t z ψ hψ
    have e₁ : toUnit (Over.mk t) ≫ e ≫ i = 1 := by rw [he, MonObj.comp_one]
    have e₂ : Spec.map (σ ≫ α ≫ ψ) = (toUnit (Over.mk t) ≫ e).left ≫ ε.hom := by
      have e₃ : Spec.map (α ≫ ψ) = t := by
        rw [Spec.map_comp, hψ, hα, Category.assoc, Iso.hom_inv_id_assoc]
        exact Over.w z
      have e₄ : (toUnit (Over.mk t)).left = t := (Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk t)))
      rw [Spec.map_comp, e₃, hσ, Over.comp_left, e₄]
      exact (Category.assoc _ _ _).symm
    have : Mono i := Over.mono_of_mono_left i
    rw [← e₁, ← Category.assoc, cancel_mono, ← Spec.map_injective.eq_iff, e₂, hψ, cancel_mono]
    exact ⟨fun h => by rw [h], Over.OverMorphism.ext⟩
  obtain ⟨f, hf, H⟩ := exists_mul_sub_eq_zero α.hom hαf σ.hom
    (fun r => congrArg (fun q => q.hom r) hασ) x (by
      intro C _ ψ κ hψ b
      let d : Sp C ⟶ Z.left := Spec.map (CommRingCat.ofHom ψ) ≫ ε.inv
      let t : Sp C ⟶ Sp K := spMap κ
      have hd : d ≫ Z.hom = t ≫ spMap x := by
        simp only [d, t, spMap, Category.assoc, ← hα, ← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext hψ
      have hdi : (d ≫ i.left) ≫ A.hom = t ≫ spMap x := by
        rw [Category.assoc, Over.w i, hd]
      let y : Over.mk t ⟶ A₀ := Over.homMk (h₀.1.lift _ _ hdi) (h₀.1.lift_snd _ _ _)
      let z : Over.mk (t ≫ spMap x) ⟶ Z := Over.homMk d hd
      have hz : z ≫ i = pushPt h₀.1.w y := Over.OverMorphism.ext (h₀.1.lift_fst _ _ hdi).symm
      have hL₀ : (L.pull φ₀).IsLB := DVR.linComb_isLB _ hL _ _
      have hy : y = 1 := hk _ t y (memKL_of_push h₀ hL hL₀ (lbIso_self hL₀) y ((hZ _ _).2 ⟨z, hz⟩))
      have hy' : pushPt h₀.1.w y = 1 := (congrArg (pushHom h₀ (Over.mk t)) hy).trans (map_one _)
      have := (key C _ z (CommRingCat.ofHom ψ) (by
        show _ = (_ ≫ ε.inv) ≫ ε.hom
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])).1 (hz.trans hy')
      exact congrArg (fun q => q.hom b) this)
  refine ⟨f, hf, fun R' _ φ A' _ π hu h C _ t y hy => ?_⟩
  have hL' : (L.pull π).IsLB := DVR.linComb_isLB _ hL _ _
  obtain ⟨z, hz⟩ := (hZ _ _).1 (memKL_push h hL hL' (lbIso_self hL') t y hy)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (R := Γ(Z.left, ⊤)) (S := CommRingCat.of C) (z.left ≫ ε.hom)
  obtain ⟨τ, rfl⟩ := Spec.map_surjective t
  have hc : α ≫ ψ = CommRingCat.ofHom φ ≫ τ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_comp, hα, hψ, Category.assoc, Iso.hom_inv_id_assoc]
    exact Over.w z)
  have hu' : IsUnit (ψ.hom (α.hom f)) := by
    have : ψ.hom (α.hom f) = τ.hom (φ f) := congrArg (fun q => q.hom f) hc
    rw [this]
    exact hu.map _
  have h₁ : z ≫ i = 1 := (key C _ z ψ hψ).2 (CommRingCat.hom_ext (RingHom.ext fun b => by
    have := congrArg ψ.hom (H b)
    rw [map_mul, map_zero, hu'.mul_right_eq_zero, map_sub, sub_eq_zero] at this
    exact this))
  have inj : ∀ {T : Over (Sp R')} {u v : T ⟶ A'}, pushPt h.1.w u = pushPt h.1.w v → u = v := fun {T u v} e =>
    Over.OverMorphism.ext (h.1.hom_ext (congrArg (fun q => q.left) e) (by rw [Over.w, Over.w]))
  exact inj ((hz.symm.trans h₁).trans (map_one (pushHom h (Over.mk (Spec.map τ)))).symm)
end GlobalTheory.KTrivSpread
