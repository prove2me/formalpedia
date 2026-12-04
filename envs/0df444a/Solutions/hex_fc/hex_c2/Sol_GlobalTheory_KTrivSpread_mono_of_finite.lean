-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.mono_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:28:54.64171+00:00
-- url     : https://prove2.me/submissions/5e79c7fa-c1db-43c4-b1f7-317d5a03850f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivOfGeneric
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_DenseFibreIso_exists_smul_eq_zero
import Theorems.hex_75.hex_a4.Thm_GlobalTheory_DenseFibreIso_isPullback_tensor
import Theorems.hex_9d.hex_31.Thm_GlobalTheory_DenseFibreIso_surjective_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_64.hex_66.Thm_GlobalTheory_IsGradedMap_surjective_iff
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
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



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.UU
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KTrivSpread
namespace GlobalTheory.KTrivSpread
theorem _root_.solution {R : Type} [CommRing R] {X : Scheme.{0}} (h : X ⟶ Sp R) [IsFinite h] (e : Sp R ⟶ X)
    (H : ∀ p : PrimeSpectrum R, ∃ (V : Type) (_ : CommRing V) (φ : R →+* V),
      p ∈ Set.range (PrimeSpectrum.comap φ) ∧ ∀ (T : Scheme.{0}) (a : T ⟶ Sp V) (y : T ⟶ X),
        y ≫ h = a ≫ spMap φ → y = a ≫ spMap φ ≫ e) : Mono h := by
  have : IsAffine X := isAffine_of_isAffineHom h
  obtain ⟨B, ψ, i, hi, rfl⟩ : ∃ (B : CommRingCat.{0}) (ψ : CommRingCat.of R ⟶ B) (i : X ⟶ Spec B),
      IsIso i ∧ h = i ≫ Spec.map ψ :=
    ⟨_, Spec.preimage (X.isoSpec.inv ≫ h), X.isoSpec.hom, inferInstance, by simp⟩
  have hf : IsFinite (Spec.map ψ) := by
    rw [← IsIso.inv_hom_id_assoc i (Spec.map ψ)]
    infer_instance
  let : Algebra R B := ψ.hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1 hf)
  have hs : Function.Surjective ψ.hom := by
    let N : Submodule R B := LinearMap.range (Algebra.linearMap R B)
    suffices hs : Subsingleton (B ⧸ N) from LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hs)
    rw [← Module.support_eq_empty_iff (R := R), Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨V, _, φ, ⟨m, rfl⟩, hV⟩ := H p
    let : Algebra R V := φ.toAlgebra
    have e₁ := hV _ (spMap (Algebra.TensorProduct.includeLeftRingHom : V →+* V ⊗[R] B))
      (spMap (Algebra.TensorProduct.includeRight.toRingHom : B →+* V ⊗[R] B) ≫ inv i) (by
        rw [Category.assoc, IsIso.inv_hom_id_assoc]
        exact (DenseFibreIso.isPullback_tensor R V B).w.symm)
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← Spec.map_preimage (e ≫ i), ← Spec.map_comp,
      ← Spec.map_comp] at e₁
    have e₂ := Spec.map_injective e₁
    have e₃ : ∀ b : B, (1 : V) ⊗ₜ[R] b = φ ((Spec.preimage (e ≫ i)).hom b) ⊗ₜ[R] (1 : B) := fun b =>
      congrArg (fun q => q.hom b) e₂
    have hsurj : Function.Surjective (Algebra.TensorProduct.includeLeftRingHom : V →+* V ⊗[R] B) := by
      intro z
      induction z with
      | zero => exact ⟨0, map_zero _⟩
      | add y z hy hz =>
        obtain ⟨y, rfl⟩ := hy
        obtain ⟨z, rfl⟩ := hz
        exact ⟨y + z, map_add _ _ _⟩
      | tmul c b =>
        refine ⟨c * φ ((Spec.preimage (e ≫ i)).hom b), ?_⟩
        rw [map_mul, Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
          ← e₃, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    have := (DenseFibreIso.surjective_iff V).1 hsurj
    obtain ⟨a, ha, ha'⟩ := DenseFibreIso.exists_smul_eq_zero (A := R) (N := B ⧸ N) V m
    exact ha (Module.mem_support_iff_of_finite.1 hp (Module.mem_annihilator.2 ha'))
  have := IsClosedImmersion.spec_of_surjective ψ hs
  infer_instance
end GlobalTheory.KTrivSpread
