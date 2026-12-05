-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.hasLocalCoordsOnSmoothHypersurface_of_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:47.638173+00:00
-- url     : https://prove2.me/submissions/1c5a2906-e0f1-4da0-8c12-ad9cdd4646ac

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_e4.hex_4f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianChartChange
import Definitions.hex_0d.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothHypersurfaceLocalCoordinates
import Definitions.hex_dd.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_DerivationLiftAndDeterminant
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_48.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsHypersurfaceRestriction
import Theorems.hex_d2.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_det_derivation_notMem_comap_of_eq_one_or_mem
import Theorems.hex_e9.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_basisKaehler_det_eq_jacobian_det
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_d5.hex_03.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictToStrictTransform_domain
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_1b.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictToSubscheme_coord
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_61.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_eq_sum_smul_partialDeriv
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_12.hex_42.Thm_FunctorialResolution_EmbeddedResolution_det_eq_det_submatrix_of_col_eq_single
import Theorems.hex_f5.hex_94.Thm_FunctorialResolution_EmbeddedResolution_etaleChart_numCoords_add_one_of_hypersurface
import Theorems.hex_5c.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_coord_mem_primeIdealOf
import Theorems.hex_95.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_restrict_coord_eq_of_jacobianDet_notMem
import Theorems.hex_af.hex_18.Thm_FunctorialResolution_EmbeddedResolution_exists_unit_mul_coord_of_span_eq
import Theorems.hex_67.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_span_image_map_of_le
import Theorems.hex_e3.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_primeIdealOf
import Theorems.hex_23.hex_29.Thm_FunctorialResolution_EmbeddedResolution_liftDerivationOfKerEqSpan_apply
import Theorems.hex_92.hex_22.Thm_FunctorialResolution_EmbeddedResolution_mem_basicOpen_of_notMem_primeIdealOf
import Theorems.hex_01.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_mem_support_of_ideal_le_primeIdealOf
import Theorems.hex_b4.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_notMem_basicOpen_of_mem_primeIdealOf
import Theorems.hex_f3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_restrictIdeal_eq_top
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_5a.hex_18.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_coordIdeal_of_ideal_eq_span
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
import Theorems.hex_3e.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_sectionsAlgebraMap_appLE_apply
import Theorems.hex_c8.hex_72.Thm_P2M_FunctorialResolution_EmbeddedResolution_ker_comp_subscheme__ideal_eq_comap_7e7349a281e7
import Theorems.hex_7f.hex_37.Thm_P2M_FunctorialResolution_EmbeddedResolution_le_ker_comp_subscheme__0da5f0ebbe52
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupChart.restrictToStrictTransform_domain
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem appLE_preimage_naturality {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2
section
variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
end
private theorem primeIdealOf_eq_comap_primeIdealOf {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      mem_basicOpen_of_notMem_primeIdealOf hW hy _ hcon
    rw [← hbo s] at hyb
    exact notMem_basicOpen_of_mem_primeIdealOf hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      mem_basicOpen_of_notMem_primeIdealOf hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact notMem_basicOpen_of_mem_primeIdealOf hW hy _ hs hyb
private theorem exists_subschemeι_base_eq_of_mem_support {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx
private theorem exists_basicOpen_subschemeι_preimage_le {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpen_preimage_subschemeι H hU
  obtain ⟨g, hgle, hyg⟩ :=
    hWaff.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans hgle inf_le_left
private theorem span_image_eq_of_isUnit_mul {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
private theorem exists_equiv_subtype_ne_compatible {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (hinjγ : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (hinja : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (hj₀ : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (hfwd : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ jj : {jj : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((jj : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((jj : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨jj, i₀, hi₀, hγ₀⟩
    obtain ⟨b, hb⟩ := hfwd i₀ hi₀ _ hγ₀
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := hinjγ i₀ i hi₀ hi _ hγ₀ hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ hgj
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [hgj]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := hinja i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {jj : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((jj : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ jj, g jj = b}, ∀ jj, ((e1 jj : {b : Fin m // ∃ jj, g jj = b}) : Fin m)
        = g jj := by
    refine ⟨Equiv.ofBijective (fun jj => ⟨g jj, ⟨jj, rfl⟩⟩) ⟨?_, ?_⟩, fun jj => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, jj, rfl⟩
      exact ⟨jj, rfl⟩
  obtain ⟨e1, he1val⟩ := he1
  have hcardT : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {jj : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((jj : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {jj : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((jj : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ jj, g jj = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ jj, g jj = b} :=
    Fintype.card_subtype_compl _
  have hcard1 := Fintype.card_congr e1
  have hcardm : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {jj : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((jj : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ jj, g jj = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (jj : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((jj : Fin n))), σ jj = g ⟨jj, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun jj : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jj : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ jj, g jj = b))), ?_⟩
    intro jj hQ
    have hsymm : (Equiv.sumCompl (fun jj : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jj : Fin n)))).symm jj = Sum.inl ⟨jj, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ jj, g jj = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun jj : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jj : Fin n)))).symm jj)) = g ⟨jj, hQ⟩
    rw [hsymm]
    show ((e1 ⟨jj, hQ⟩ : {b : Fin m // ∃ jj, g jj = b}) : Fin m) = g ⟨jj, hQ⟩
    exact he1val ⟨jj, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have hjne : j ≠ j₀ := by
    intro hcon
    exact hj₀ i hi (by rw [hγ, hcon])
  have hQj : ∃ i', i' < len ∧ γ i' = some (((⟨j, hjne⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, hjne⟩, hQj⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, hjne⟩, hQj⟩ i hi hγ).symm.trans hb)
  have hσb : σ ⟨j, hjne⟩ = b := by
    rw [hσ ⟨j, hjne⟩ hQj, hgb]
  have hfin : σ.symm b = ⟨j, hjne⟩ := by
    rw [← hσb, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin
section
variable {X : Scheme.{u}} {k : Type u} [Field k]
private theorem appLE_subschemeι_chartPartialDeriv_complOrderEmb {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleChart p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : restrictIdeal H U = c.coordIdeal {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (chartPartialDeriv hU c (complOrderEmb n {j₀} i) r)
      = chartPartialDeriv (isAffineOpen_preimage_subschemeι H hU)
          (c.restrictToSubscheme hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpen_preimage_subschemeι H hU
  let instU : Algebra k Γ(X, U) := sectionsAlgebra k p U
  let instW : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    sectionsAlgebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let instcU : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have instTU : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.isScalarTower
  have instFEU : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.algebra_formallyEtale hU
  let instcW : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrictToSubscheme hU H {j₀} hH).algebra
  have instTW : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrictToSubscheme hU H {j₀} hH).isScalarTower
  have instFEW : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.restrictToSubscheme hU H {j₀} hH).algebra_formallyEtale hWaff
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact sectionsAlgebraMap_appLE_apply k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have hπsurj : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have hker : RingHom.ker π.toRingHom = Ideal.span ({c.coord j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.coord '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_span_coord hU H {j₀} hH
    have h3 : (c.coord '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.coord j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have hne : complOrderEmb n {j₀} i ≠ j₀ := by
    have hnm := complOrderEmb_notMem n {j₀} i
    simpa using hnm
  have hD0 : (EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i))) (c.coord j₀) = 0 := by
    rw [← c.etaleCoordinates_coord j₀]
    refine EtaleCoordinates.partialDeriv_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact hne (congrArg ULift.down hcon)
  set δ := EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i)) with hδdef
  set δ' := liftDerivationOfKerEqSpan π hπsurj (c.coord j₀) hker δ hD0 with hδ'def
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    liftDerivationOfKerEqSpan_apply π hπsurj (c.coord j₀) hker δ hD0 z
  have hval : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (EtaleCoordinates.coord k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : EtaleCoordinates.coord k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.restrictToSubscheme hU H {j₀} hH).coord b.down :=
      (c.restrictToSubscheme hU H {j₀} hH).etaleCoordinates_coord b.down
    have hcd : (c.restrictToSubscheme hU H {j₀} hH).coord b.down
        = π (c.coord (complOrderEmb n {j₀} b.down)) :=
      EtaleChart.restrictToSubscheme_coord c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.coord (complOrderEmb n {j₀} b.down)) = 1 := by
        rw [hb, hδdef, ← c.etaleCoordinates_coord (complOrderEmb n {j₀} i)]
        exact EtaleCoordinates.partialDeriv_coord_self k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complOrderEmb n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.coord (complOrderEmb n {j₀} b.down)) = 0 := by
        rw [hδdef, ← c.etaleCoordinates_coord (complOrderEmb n {j₀} b.down)]
        refine EtaleCoordinates.partialDeriv_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complOrderEmb n {j₀} i)) (ULift.up (complOrderEmb n {j₀} b.down)) ?_
        intro hcon
        exact hb ((complOrderEmb n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have hδ'eq : δ' = EtaleCoordinates.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [EtaleCoordinates.eq_sum_smul_partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [hval]
  show π (δ r) = EtaleCoordinates.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← hδ'eq]
  exact (hdesc r).symm
end
section
variable {P : Scheme.{u}} {k : Type u} [Field k]
end
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {P : Scheme.{u}} {k : Type u} [Field k]
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : InStrictNormalCrossingPosition p (H :: N))
    (hZ : HasStrictNormalCrossingsWith (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    HasLocalCoordsOnSmoothHypersurface p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (le_ker_comp_subschemeι H Z) hx
  have hHsm : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have hHft : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := exists_subschemeι_base_eq_of_mem_support H hxH
  obtain ⟨U₀, hxU₀, n₀, c₀, a₀, hinj₀, hnone₀, hsome₀⟩ := hN.2 x
  obtain ⟨U₁, hU₁, hxU₁, hU₁U₀⟩ := exists_isAffineOpen_mem_and_subset hxU₀
  have hdesc₁ : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → restrictIdeal ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          restrictIdeal ((H :: N)[i]'hi) U₁ = (c₀.restrict hU₁U₀).coordIdeal {j}) := by
    intro i hi
    exact ⟨fun hn => restrictIdeal_eq_top_of_le _ hU₁U₀ (hnone₀ i hi hn),
      fun j hj => restrictIdeal_eq_restrict_coordIdeal_of_le hU₁U₀ c₀ _ {j} (hsome₀ i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, hcoord⟩ :=
    exists_etaleChart_coord_mem_primeIdealOf (H :: N) x U₁ hU₁ hxU₁ (c₀.restrict hU₁U₀) a₀ hdesc₁
      (fun i i' hi hi' j h1 h2 => hinj₀ i hi i' hi' j h1 h2)
  have h0len : 0 < (H :: N).length := by simp
  have hH0 : restrictIdeal ((H :: N)[0]'h0len) U = restrictIdeal H U := by simp
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (notMem_support_of_restrictIdeal_eq_top H U x hxU ?_)
        rw [← hH0]
        exact (hdesc 0 h0len).1 hc
    | some j => exact ⟨j, rfl⟩
  have hHU : restrictIdeal H U = c.coordIdeal {j₀} := by
    rw [← hH0]
    exact (hdesc 0 h0len).2 j₀ hj₀
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpen_preimage_subschemeι H hU
  have hprimeEq : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (hWaff.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hpt : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← hpt]
    exact primeIdealOf_eq_comap_primeIdealOf H.subschemeι hU hWaff hyU
  have hyZ : y ∈ Z.support := by
    refine mem_support_of_ideal_le_primeIdealOf Z hWaff hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have hbker : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [ker_comp_subschemeι_ideal_eq_comap H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_le_primeIdealOf (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx hbker
    rw [hprimeEq, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', hinj', hnone', hsome', hZV⟩ := hZ y hyZ
  obtain ⟨V₁, hV₁, hyV₁, hV₁V⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', hU'aff, hyU', hW'V₁, hU'U⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := exists_basicOpen_subschemeι_preimage_le H hU V₁ hyU hyV₁
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have hxU' : x ∈ U' := by
    rw [← hyx]
    exact hyU'
  have hW'aff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := isAffineOpen_preimage_subschemeι H hU'aff
  have hHU' : restrictIdeal H U' = (c.restrict hU'U).coordIdeal {j₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hU'U c H {j₀} hHU
  have hZW' : restrictIdeal Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.restrict hV₁V).restrict hW'V₁).coordIdeal S' := by
    have h1 : restrictIdeal Z V₁ = (c'.restrict hV₁V).coordIdeal S' :=
      restrictIdeal_eq_restrict_coordIdeal_of_le hV₁V c' Z S' hZV
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hW'V₁ (c'.restrict hV₁V) Z S' h1
  have hmn : m + 1 = n :=
    etaleChart_numCoords_add_one_of_hypersurface p H hU'aff (c.restrict hU'U) j₀ hHU' hW'aff
      ((c'.restrict hV₁V).restrict hW'V₁) y hyU' hyU'
  have hPx' : (hU'aff.primeIdealOf ⟨x, hxU'⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (hW'aff.primeIdealOf ⟨y, hyU'⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hpt : (⟨H.subschemeι.base y, hyU'⟩ : ↥U') = ⟨x, hxU'⟩ := Subtype.ext hyx
    rw [← hpt]
    exact primeIdealOf_eq_comap_primeIdealOf H.subschemeι hU'aff hW'aff hyU'
  have hπsurj : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', hU'aff⟩
  have hcomapideal : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hW'aff⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', hU'aff⟩) := fun D =>
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE D H.subschemeι ⟨U', hU'aff⟩
      ⟨H.subschemeι ⁻¹ᵁ U', hW'aff⟩ le_rfl
  have hNsome : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      restrictIdeal (N[i]'hi) U' = (c.restrict hU'U).coordIdeal {j} := by
    intro i hi j hij
    refine restrictIdeal_eq_restrict_coordIdeal_of_le hU'U c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have hxN : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_primeIdealOf _ hU hxU ?_
    have hid : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.coord '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_span_coord hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [hid, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have hjj : j' = j := by simpa using hj'
    subst hjj
    exact hcoord (i + 1) (by simpa using hi) j' hij
  have hyND : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_primeIdealOf _ hW'aff hyU' ?_
    rw [hcomapideal, Ideal.map_le_iff_le_comap, ← hPx']
    exact ideal_le_primeIdealOf _ hU'aff hxU' (hxN i hi j hij)
  have ha'some : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have hiE : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := hnone' i hiE hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiE)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have htop' : restrictIdeal ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          restrictIdeal_eq_top_of_le _ (le_trans hW'V₁ hV₁V) htop
        exact notMem_support_of_restrictIdeal_eq_top _ _ y hyU' htop' (hyND i hi j hij)
  have hinja : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact hinj' i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have hinjγ : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have hj₀ne : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) h0len (by simpa using hi) j₀ hj₀ hcon
    omega
  obtain ⟨ρ, hρ⟩ := exists_equiv_subtype_ne_compatible hmn j₀ N.length (fun i => γ (i + 1)) a'
    hinjγ hinja hj₀ne (fun i hi j hij => ha'some i hi j hij)
  have hmatched : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.restrict hU'U).coord j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict hV₁V).restrict hW'V₁).coord b) ∧
      ((c'.restrict hV₁V).restrict hW'V₁).coord b ∈
        (hW'aff.primeIdealOf ⟨y, hyU'⟩).asIdeal := by
    intro i hi j b hij hib
    have hiE : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiE)
        = (N[i]'hi).comap H.subschemeι := by simp
    have hcoordW : restrictIdeal ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.restrict hV₁V).restrict hW'V₁).coordIdeal {b} := by
      have h1 := hsome' i hiE b hib
      rw [hE] at h1
      have h2 := restrictIdeal_eq_restrict_coordIdeal_of_le hV₁V c' _ {b} h1
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hW'V₁ (c'.restrict hV₁V) _ {b} h2
    have hspanW : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hW'aff⟩
        = Ideal.span {((c'.restrict hV₁V).restrict hW'V₁).coord b} := by
      have h := ((c'.restrict hV₁V).restrict hW'V₁).ideal_eq_span_coord hW'aff _ {b} hcoordW
      simpa using h
    have hspanU : (N[i]'hi).ideal ⟨U', hU'aff⟩
        = Ideal.span {(c.restrict hU'U).coord j} := by
      have h := (c.restrict hU'U).ideal_eq_span_coord hU'aff _ {j} (hNsome i hi j hij)
      simpa using h
    have hmapeq : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.restrict hU'U).coord j)}
        = Ideal.span {((c'.restrict hV₁V).restrict hW'V₁).coord b} := by
      rw [← hspanW, hcomapideal, hspanU, Ideal.map_span, Set.image_singleton]
    refine ⟨exists_unit_mul_coord_of_span_eq (H.subschemeι ≫ p) hW'aff
      ((c'.restrict hV₁V).restrict hW'V₁) b _ hmapeq, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← hspanW]
    exact ideal_le_primeIdealOf _ hW'aff hyU' (hyND i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (wbb : Γ(P, U'))
      (vbb : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom wbb
          = (vbb : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict hV₁V).restrict hW'V₁).coord b ∧
      (vbb = 1 ∨ ((c'.restrict hV₁V).restrict hW'V₁).coord b ∈
        (hW'aff.primeIdealOf ⟨y, hyU'⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        wbb = (c.restrict hU'U).coord j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, hv⟩, hmem⟩ := hmatched i hi j b hij hib
      refine ⟨(c.restrict hU'U).coord j, v, hv, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' hib'
      have hii : i' = i := hinja i' i hi' hi b hib' hib
      subst hii
      have hjj : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [hjj]
    · obtain ⟨wbb, hwbb⟩ := hπsurj (((c'.restrict hV₁V).restrict hW'V₁).coord b)
      refine ⟨wbb, 1, ?_, Or.inl rfl, ?_⟩
      · rw [hwbb]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose wb vb hvb1 hvb2 hvb3 using hlift
  obtain ⟨w, hw0, hwρ⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.restrict hU'U).coord j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = wb b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.restrict hU'U).coord j₀
      else wb (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have hne : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.restrict hU'U).coord j₀
        else wb (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = wb b
      rw [dif_neg hne]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), hne⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let instkU : Algebra k Γ(P, U') := sectionsAlgebra k p U'
  let instcU : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict hU'U).algebra
  have instTU : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict hU'U).isScalarTower
  have instFEU : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict hU'U).algebra_formallyEtale hU'aff
  let instkW : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    sectionsAlgebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let instcW : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict hV₁V).restrict hW'V₁).algebra
  have instTW : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict hV₁V).restrict hW'V₁).isScalarTower
  have instFEW : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.restrict hV₁V).restrict hW'V₁).algebra_formallyEtale hW'aff
  let instcA : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict hU'U).restrictToSubscheme hU'aff H {j₀} hHU').algebra
  have instTA : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict hU'U).restrictToSubscheme hU'aff H {j₀} hHU').isScalarTower
  have instFEA : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict hU'U).restrictToSubscheme hU'aff H {j₀} hHU').algebra_formallyEtale hW'aff
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have hιAex : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      complOrderEmb n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact exists_complOrderEmb_eq n {j₀} (by simpa using (ρ b).2)
  choose ιA hιA using hιAex
  have hιAinj : Function.Injective ιA := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← hιA a, ← hιA b, hab]
    exact ρ.injective (Subtype.ext h)
  have hιAbij : Function.Bijective ιA := by
    refine (Fintype.bijective_iff_injective_and_card ιA).mpr ⟨hιAinj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have hcompat : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = EtaleCoordinates.partialDeriv k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (ιA a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := appLE_subschemeι_chartPartialDeriv_complOrderEmb hU'aff (c.restrict hU'U) H j₀ hHU' (ιA a) r
    rw [hιA a] at h
    exact h
  have hdet : IsUnit (Matrix.of fun a b : Fin m =>
      EtaleCoordinates.partialDeriv k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (ιA a))
        (((c'.restrict hV₁V).restrict hW'V₁).coord b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (ιA t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective ιA hιAbij).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, hτapp⟩ := hτ
    have h1 : IsUnit (((EtaleCoordinates.basisKaehler k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(EtaleCoordinates.basisKaehler k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((EtaleCoordinates.basisKaehler k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(EtaleCoordinates.basisKaehler k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            EtaleCoordinates.partialDeriv k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (ιA a))
              (((c'.restrict hV₁V).restrict hW'V₁).coord b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          EtaleCoordinates.partialDeriv k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (ιA a))
            (((c'.restrict hV₁V).restrict hW'V₁).coord b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        EtaleCoordinates.basisKaehler_apply, hτapp,
        ← EtaleCoordinates.partialDeriv_apply,
        ((c'.restrict hV₁V).restrict hW'V₁).etaleCoordinates_coord t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, hFsucc⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, hFsucc] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, hFsucc] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [hFsucc, hFsucc] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact hFsucc b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.restrict hU'U).etaleCoordinates_coord j₀]
    exact EtaleCoordinates.partialDeriv_coord k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (wb b) := by
    ext a b
    show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (wb b)
    rw [hesucc a, hesucc b, hwρ b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (wb b)).det := by
    rw [det_eq_det_submatrix_of_col_eq_single e _ hcol]
    exact congrArg Matrix.det hsub
  have hnotmem := det_derivation_notMem_comap_of_eq_one_or_mem (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => EtaleCoordinates.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (ιA a)))
    hcompat wb vb (fun b => ((c'.restrict hV₁V).restrict hW'V₁).coord b) hvb1
    (hW'aff.primeIdealOf ⟨y, hyU'⟩).asIdeal
    (hW'aff.primeIdealOf ⟨y, hyU'⟩).isPrime.ne_top hvb2 hdet
  have hdet0 : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (hU'aff.primeIdealOf ⟨x, hxU'⟩).asIdeal := by
    rw [hM, hPx']
    exact hnotmem
  have hdet : ((EtaleCoordinates.basisKaehler k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (hU'aff.primeIdealOf ⟨x, hxU'⟩).asIdeal := by
    rw [basisKaehler_det_eq_jacobian_det k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact hdet0
  obtain ⟨V', hV'aff, hV'U', hxV', c₃, hc₃⟩ :=
    exists_etaleChart_restrict_coord_eq_of_jacobianDet_notMem hU'aff
      (c.restrict hU'U) hxU' w hdet
  have hV'U : V' ≤ U := le_trans hV'U' hU'U
  have hpreV' : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => hV'U' ha
  refine ⟨V', hV'aff, hxV', n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV'aff c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', hU'aff⟩ = Ideal.span {(c.restrict hU'U).coord j₀} := by
      have h := (c.restrict hU'U).ideal_eq_span_coord hU'aff H {j₀} hHU'
      simpa using h
    have h2 := ideal_eq_span_image_map_of_le H hU'aff hV'aff hV'U' _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : restrictIdeal (N[i]'hi) U = ⊤ := by simpa using h
    exact restrictIdeal_eq_top_of_le _ hV'U h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := ha'some i hi j hij
    have hρb : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have hwj : w (ULift.up j) = (c.restrict hU'U).coord j := by
      have h1 : w (ULift.up j) = wb b := by
        rw [← hρb]
        exact hwρ b
      rw [h1]
      exact hvb3 b i hi j hij hb
    refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV'aff c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', hU'aff⟩ = Ideal.span {(c.restrict hU'U).coord j} := by
      have h := (c.restrict hU'U).ideal_eq_span_coord hU'aff _ {j} (hNsome i hi j hij)
      simpa using h
    have h2 := ideal_eq_span_image_map_of_le (N[i]'hi) hU'aff hV'aff hV'U' _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, hwj]
  · intro i i' hi hi' j h1 h2
    exact hinjγ i i' hi hi' j h1 h2
  · have hZideal : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', hW'aff⟩
        = Ideal.span (((c'.restrict hV₁V).restrict hW'V₁).coord '' (S' : Set (Fin m))) :=
      ((c'.restrict hV₁V).restrict hW'V₁).ideal_eq_span_coord hW'aff Z S' hZW'
    have hZres : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', isAffineOpen_preimage_subschemeι H hV'aff⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE hpreV').op).hom ''
            (((c'.restrict hV₁V).restrict hW'V₁).coord '' (S' : Set (Fin m)))) :=
      ideal_eq_span_image_map_of_le Z hW'aff (isAffineOpen_preimage_subschemeι H hV'aff)
        hpreV' _ hZideal
    rw [hZres, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (span_image_eq_of_isUnit_mul (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.coord ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE hpreV').op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.restrict hV₁V).restrict hW'V₁).coord b) := by
      rw [hc₃ ((ρ b : Fin n)), appLE_preimage_naturality H.subschemeι hV'U' hpreV', hwρ b,
        hvb1 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE hpreV').op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩
end FunctorialResolution.EmbeddedResolution
