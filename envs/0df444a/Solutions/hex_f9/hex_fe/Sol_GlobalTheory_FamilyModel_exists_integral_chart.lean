-- Prove2me | solution 1 for GlobalTheory.FamilyModel.exists_integral_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:15.674755+00:00
-- url     : https://prove2.me/submissions/5885298e-d902-4d8b-aec6-1822aadb90eb

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_01.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCoverStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_af.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyZOnOfComponents
import Theorems.hex_b1.hex_c6.Thm_GlobalTheory_FamilyModel_exists_isDomain_away
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FamilyModel_injective_of_flat
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_eq_of_specializes_of_mem_genericPoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamilyModel
namespace GlobalTheory.FamilyModel
theorem _root_.solution {o : Type} [CommRing o] [IsDomain o] [IsNoetherianRing o] {X : Scheme.{0}} [IsReduced X]
    (s : X ⟶ Sp o) [LocallyOfFiniteType s] [Flat s] {ξ : X} (hξ : ξ ∈ genericPoints X)
    {R₀ : Type} [CommRing R₀] (x : Sp R₀ ⟶ X) [IsOpenImmersion x] (hx : ξ ∈ Set.range x) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra o Ω) (R : Subalgebra o Ω) (φ : R₀ →+* R),
      IsOpenImmersion (spMap φ ≫ x) ∧ ξ ∈ Set.range (spMap φ ≫ x) ∧ (spMap φ ≫ x) ≫ s = spMap (algebraMap o R) ∧ R.FG ∧
      (∀ z : Ω, ∃ a ∈ R, ∃ c ∈ R, z = a / c) ∧ Function.Injective (algebraMap o Ω) := by
  obtain ⟨β, hβ⟩ := Spec.map_surjective (x ≫ s)
  obtain ⟨p, rfl⟩ := hx
  have hft : β.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hβ]; infer_instance
  letI : Algebra o R₀ := β.hom.toAlgebra
  have : Algebra.FiniteType o R₀ := hft
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing o R₀
  have : IsReduced (Sp R₀) := isReduced_of_isOpenImmersion x
  have : _root_.IsReduced R₀ := (affine_isReduced_iff (CommRingCat.of R₀)).1 this
  obtain ⟨f, hf, hd⟩ := exists_isDomain_away (show PrimeSpectrum R₀ from p).asIdeal fun q hq hle => by
    have h1 : (show Sp R₀ from (⟨q, hq⟩ : PrimeSpectrum R₀)) ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).1 hle
    exact congrArg PrimeSpectrum.asIdeal
      (x.isOpenEmbedding.injective (eq_of_specializes_of_mem_genericPoints hξ (h1.map x.continuous)))
  let L := Localization.Away f
  let Ω := FractionRing L
  let j := IsScalarTower.toAlgHom o L Ω
  let e : L ≃ₐ[o] j.range := AlgEquiv.ofInjective j (IsFractionRing.injective L Ω)
  have hiso : IsIso (spMap (e : L →+* j.range)) := by
    have : IsIso (CommRingCat.ofHom (e : L →+* j.range)) := e.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  have ho : IsOpenImmersion (spMap ((e : L →+* j.range).comp (algebraMap R₀ L)) ≫ x) := by
    rw [← spMap_comp]; infer_instance
  have hs : (spMap ((e : L →+* j.range).comp (algebraMap R₀ L)) ≫ x) ≫ s = spMap (algebraMap o j.range) := by
    rw [Category.assoc, ← hβ]
    refine (spMap_comp β.hom _).trans (congrArg spMap (RingHom.ext fun a => ?_))
    exact e.commutes a
  refine ⟨Ω, inferInstance, inferInstance, j.range, _, ho, ?_, hs, ?_, fun z => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range L f).ge hf
    obtain ⟨q', rfl⟩ := (spMap (e : L →+* j.range)).surjective q
    refine ⟨q', ?_⟩
    rw [← spMap_comp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg x hq
  · have : Algebra.FiniteType o L := Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance
    exact (Subalgebra.fg_iff_finiteType _).2 (this.equiv e)
  · obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := L) z
    exact ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
  · have hfl : Flat (spMap (algebraMap o j.range)) := by rw [← hs]; infer_instance
    have h2 : (algebraMap o j.range).Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hfl
    have h3 := injective_of_flat h2
    exact fun a b h => h3 (Subtype.ext h)
end GlobalTheory.FamilyModel
