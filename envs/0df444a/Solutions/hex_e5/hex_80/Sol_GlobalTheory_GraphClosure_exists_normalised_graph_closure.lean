-- Prove2me | solution 1 for GlobalTheory.GraphClosure.exists_normalised_graph_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:00:05.117518+00:00
-- url     : https://prove2.me/submissions/4c19870a-296d-4182-8b4a-23623514c7e4

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Theorems.hex_ba.hex_84.Thm_GlobalTheory_GraphClosure_charZero_residueField_of_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b5.hex_e6.Thm_GlobalTheory_flat_normalization
import Theorems.hex_eb.hex_d0.Thm_GlobalTheory_isFinite_fromNormalization_of_locallyOfFiniteType
import Theorems.hex_dc.hex_b1.Thm_GlobalTheory_isProjOver_comp_of_isFinite
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_69.hex_6c.Thm_GlobalTheory_isPullback_toNormalization_of_mono
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GraphClosure
namespace GlobalTheory.GraphClosure
theorem _root_.solution : ∀ (O O₂ : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [CommRing O₂] (b : O₂ →+* O) (X₁ X₂ : Scheme.{0}) (s₁ : X₁ ⟶ Sp O) (s₂ : X₂ ⟶ Sp O₂) (U : X₁.Opens) (g : U.toScheme ⟶ X₂), IsProjOver s₁ → IsProjOver s₂ → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X₁ → Flat s₁ → g ≫ s₂ = U.ι ≫ s₁ ≫ spMap b → ∃ (X' : Scheme.{0}) (f₁ : X' ⟶ X₁) (f₂ : X' ⟶ X₂) (j : U.toScheme ⟶ X'), IsProjOver (f₁ ≫ s₁) ∧ ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X' ∧ Flat (f₁ ≫ s₁) ∧ IsPullback j (𝟙 U.toScheme) f₁ U.ι ∧ Dense (Set.range j) ∧ j ≫ f₂ = g ∧ IsFinite (prod.lift f₁ f₂) := by
  intro O O₂ _ _ _ _ b X₁ X₂ s₁ s₂ U g h₁ h₂ hn _ w
  have : IsProper s₁ := ((isProjOver_iff_isProper_and_exists_isAmpleLB s₁).mp h₁).1
  have : IsProper s₂ := ((isProjOver_iff_isProper_and_exists_isAmpleLB s₂).mp h₂).1
  have := GlobalTheory.IsNormalScheme.of_pred hn
  have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian s₁
  obtain ⟨P, p₁, p₂, H, hP⟩ : ∃ (P : Scheme.{0}) (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂),
      IsPullback p₁ p₂ (s₁ ≫ spMap b) s₂ ∧ IsProjOver (p₁ ≫ s₁) :=
    ⟨_, _, _, ((IsPullback.of_hasPullback s₁ (pullback.snd s₂ (spMap b))).paste_vert
      (IsPullback.of_hasPullback s₂ (spMap b)).flip),
      ProjSpace.isProjOver_pullback h₁ (ProjSpace.isProjOver_pullback_snd b h₂)⟩
  have : IsProper p₁ := MorphismProperty.of_isPullback H.flip ‹IsProper s₂›
  let h : U.toScheme ⟶ P := H.lift U.ι g w.symm
  have e₁ : h ≫ p₁ = U.ι := H.lift_fst _ _ _
  have e₂ : h ≫ p₂ = g := H.lift_snd _ _ _
  have : QuasiCompact (h ≫ p₁) := e₁ ▸ inferInstance
  have : QuasiCompact h := .of_comp h p₁
  have : IsSeparated (h ≫ p₁) := e₁ ▸ inferInstance
  have : IsSeparated h := .of_comp h p₁
  have : LocallyOfFiniteType (h ≫ p₁) := e₁ ▸ inferInstance
  have : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h p₁
  have : IsFinite h.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType (o := CommRingCat.of O) h (p₁ ≫ s₁)
      fun x hx => charZero_residueField_of_flat (U.ι ≫ s₁) hx
  have : Flat (h.toNormalization ≫ (h.fromNormalization ≫ p₁) ≫ s₁) := by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc, reassoc_of% e₁]
    infer_instance
  let c : U.toScheme ⟶ pullback p₁ U.ι := pullback.lift h (𝟙 _) (by simpa using e₁)
  have hc₁ : c ≫ pullback.fst _ _ = h := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion (c ≫ pullback.snd _ _) := by rw [hc₂]; infer_instance
  have : IsClosedImmersion c := .of_comp c (pullback.snd _ _)
  have Q := (isPullback_toNormalization_of_mono c (pullback.fst p₁ U.ι) h hc₁.symm).paste_vert
    (IsPullback.of_hasPullback p₁ U.ι)
  rw [hc₂] at Q
  have : IsSeparated (terminal.from X₂) := by
    rw [← terminal.comp_from s₂]; infer_instance
  have : IsSeparated (prod.fst : X₁ ⨯ X₂ ⟶ X₁) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' X₁ X₂).flip this
  have : IsProper (prod.lift p₁ p₂ ≫ prod.fst) := by rwa [prod.lift_fst]
  have : IsProper (prod.lift p₁ p₂) := .of_comp _ prod.fst
  have : Mono (prod.lift p₁ p₂) := ⟨fun u v e => H.hom_ext
    (by simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) e)
    (by simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) e)⟩
  have : IsClosedImmersion (prod.lift p₁ p₂) :=
    (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩
  refine ⟨h.normalization, h.fromNormalization ≫ p₁, h.fromNormalization ≫ p₂, h.toNormalization, ?_,
    IsNormalScheme.pred _, flat_normalization h _, Q, h.toNormalization.denseRange, by simp [e₂], ?_⟩
  · rw [Category.assoc]
    exact isProjOver_comp_of_isFinite _ hP
  · rw [← prod.comp_lift]
    infer_instance
end GlobalTheory.GraphClosure
