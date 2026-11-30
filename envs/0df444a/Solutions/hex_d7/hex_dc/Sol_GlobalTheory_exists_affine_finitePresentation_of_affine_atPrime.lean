-- Prove2me | solution 1 for GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:50.780978+00:00
-- url     : https://prove2.me/submissions/335a570b-46bd-4e9d-b117-8d751479533c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductAlgEquivOfIsPullbackSpec
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullbackStatement
import Definitions.hex_a9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreads
import Theorems.hex_54.hex_2c.Thm_GlobalTheory_AmpleSpreadAt_exists_isAffineOpen_preimage_basicOpen
import Theorems.hex_53.hex_ba.Thm_GlobalTheory_AmpleSpread_exists_isAffineOpen_preimage_basicOpen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_T_compact_open_descends_localization_pullback
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_tensorProduct_algEquiv_of_isPullback_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R) [LocallyOfFinitePresentation π] [QuasiCompact π] [QuasiSeparated π] (C' : Type) [CommRing C'] [Algebra (Localization.AtPrime q.asIdeal) C'] (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens) (e' : Sp C' ≅ U'.toScheme), e'.hom ≫ U'.ι ≫ pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) = spMap (algebraMap (Localization.AtPrime q.asIdeal) C') → ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.FinitePresentation R B) (U₁ : T.Opens) (e₁ : Sp B ≅ U₁.toScheme), e₁.hom ≫ U₁.ι ≫ π = spMap (algebraMap R B) ∧ pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) ⁻¹ᵁ U₁ = U' ∧ Nonempty (((Localization.AtPrime q.asIdeal) ⊗[R] B) ≃ₐ[(Localization.AtPrime q.asIdeal)] C') := by
  intro R _ q T π _ _ _ C' _ _ U' e' he'
  have H := IsPullback.of_hasPullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))
  set φ := pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) with hφ
  set π' := pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) with hπ'
  have hU' : IsAffineOpen U' := IsAffine.of_isIso e'.inv
  obtain ⟨U₀, hc, h₀⟩ := GlobalTheory.T.compact_open_descends_localization_pullback R q T π U' hU'.isCompact
  rw [← hφ] at h₀
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated π
  have : CompactSpace U₀.toScheme := isCompact_iff_compactSpace.mp hc
  have : QuasiCompact U₀.ι := inferInstance
  have : IsAffine (φ ⁻¹ᵁ U₀) := by rw [h₀]; exact hU'
  obtain ⟨g, hg, h₁⟩ := GlobalTheory.AmpleSpreadAt.exists_isAffineOpen_preimage_basicOpen
    ((isPullback_morphismRestrict φ U₀).paste_vert H)
  have h₂ : IsAffineOpen (U₀.ι ''ᵁ U₀.ι ⁻¹ᵁ π ⁻¹ᵁ PrimeSpectrum.basicOpen g) :=
    h₁.image_of_isOpenImmersion U₀.ι
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h₂
  have h₃ : φ ⁻¹ᵁ (U₀ ⊓ π ⁻¹ᵁ PrimeSpectrum.basicOpen g) = U' := by
    rw [Scheme.Hom.preimage_inf, h₀, inf_eq_left]
    intro z _
    have hz : (φ ≫ π) z ∈ (PrimeSpectrum.basicOpen g : (Sp R).Opens) := by
      rw [H.w]
      have hu : IsUnit (algebraMap R (Localization.AtPrime q.asIdeal) g) :=
        IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨g, hg⟩ : q.asIdeal.primeCompl)
      intro hm
      exact (π' z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
    exact hz
  generalize U₀ ⊓ π ⁻¹ᵁ PrimeSpectrum.basicOpen g = U₁ at h₂ h₃
  subst h₃
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (R := CommRingCat.of R) (S := Γ(T, U₁))
    (h₂.isoSpec.inv ≫ U₁.ι ≫ π)
  letI : Algebra R Γ(T, U₁) := ψ.hom.toAlgebra
  have hψ' : h₂.isoSpec.inv ≫ U₁.ι ≫ π = spMap (algebraMap R Γ(T, U₁)) := hψ.symm
  have hfp : LocallyOfFinitePresentation (Spec.map ψ) := by rw [hψ]; infer_instance
  have hfp' : ψ.hom.FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hfp
  refine ⟨Γ(T, U₁), inferInstance, inferInstance, hfp', U₁, h₂.isoSpec.symm, hψ', rfl, ?_⟩
  have H₁ := (isPullback_morphismRestrict φ U₁).paste_vert H
  refine tensorProduct_algEquiv_of_isPullback_spec R _ Γ(T, U₁) C' (e'.hom ≫ φ ∣_ U₁ ≫ h₂.isoSpec.hom) ?_
  refine H₁.of_iso e'.symm h₂.isoSpec (Iso.refl _) (Iso.refl _) (by simp) ?_ ?_ (by simp)
  · rw [← he']; simp
  · rw [← hψ']; simp
end GlobalTheory
