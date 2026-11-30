-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_etale_maxContactIdeal_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:13.720421+00:00
-- url     : https://prove2.me/submissions/8e8cecb0-5a3a-4516-8aa5-b4d5afe9971a

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_07.hex_3e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_EtaleMaxContactComparison
import Theorems.hex_88.hex_16.Thm_FunctorialResolution_EmbeddedResolution_idealSheafData_eq_of_forall_comap_eq
import Theorems.hex_bf.hex_86.Thm_AlgebraicGeometry_quasiCompact_of_compactSpace_of_subsingleton
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_40.hex_22.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_comap
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_0b.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_etale_sigmaDesc
import Theorems.hex_19.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_isClosed_orderAtLeastLocus
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
private theorem comap_eq_ker_pullback_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl
open CategoryTheory.Limits in
private theorem iUnion_range_sigmaι_base_eq_univ {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩
private theorem derivIdealSheafIterate_congr_of_eq_of_eq (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    derivIdealSheafIterate k p r I = derivIdealSheafIterate k q r J := by
  subst hpq
  subst hIJ
  rfl
private theorem hom_ext_of_opens_cover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)
open CategoryTheory.Limits in
private theorem subschemeι_comp_eq_of_forall_sigmaι_comap {ι : Type u} (Wf : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ Wf).IdealSheafData) (a b : (∐ Wf) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι Wf i)).subschemeι ≫ Sigma.ι Wf i ≫ a
            = (M.comap (Sigma.ι Wf i)).subschemeι ≫ Sigma.ι Wf i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine hom_ext_of_opens_cover
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι Wf i).base) := by
      rw [iUnion_range_sigmaι_base_eq_univ]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι Wf i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).toScheme ⟶ Wf i,
        α ≫ Sigma.ι Wf i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).toScheme
          ⟶ pullback (Sigma.ι Wf i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι Wf i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have hker : Scheme.Hom.ker ((M.comap (Sigma.ι Wf i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι Wf i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (comap_eq_ker_pullback_fst (Sigma.ι Wf i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι Wf i) M.subschemeι
          ⟶ (M.comap (Sigma.ι Wf i)).subscheme,
        u ≫ (M.comap (Sigma.ι Wf i)).subschemeι
          = pullback.fst (Sigma.ι Wf i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ hker, IsClosedImmersion.lift_fac _ _ hker⟩
    have keyA : (M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι Wf i)).subschemeι ≫ Sigma.ι Wf i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι Wf i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [keyA]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1
open CategoryTheory.Limits in
private theorem exists_etale_maxContactIdeal_comparison_of_finite_cover {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (pts : ι → ↥P)
    (c : ∀ i, EtaleMaxContactComparison k p A μ N H₁ H₂ (pts i))
    (hcov : orderAtLeastLocus A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (hlft : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      orderAtLeastLocus A μ ⊆ Set.range ⇑g₁.base ∧
      orderAtLeastLocus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@maxContactIdeal k _ _ V (g₁ ≫ p) hlft (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@maxContactIdeal k _ _ V (g₁ ≫ p) hlft (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hWaff : ∀ i, IsAffine (c i).W := fun i => (c i).isAffine
  have hWe₁ : ∀ i, Etale (c i).f₁ := fun i => (c i).etale_f₁
  have hWe₂ : ∀ i, Etale (c i).f₂ := fun i => (c i).etale_f₂
  have hWlft : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).lft_f₁
  have hoi : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have hVaff : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    etale_sigmaDesc (fun i => (c i).f₁) fun i => (c i).etale_f₁
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    etale_sigmaDesc (fun i => (c i).f₂) fun i => (c i).etale_f₂
  have hlft : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have hcsV : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.quasiCompact_of_compactSpace_of_subsingleton
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, hlft, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine idealSheafData_eq_of_forall_comap_eq (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigmaι_base_eq_univ _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_A
  · refine idealSheafData_eq_of_forall_comap_eq (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigmaι_base_eq_univ _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_H
  · refine List.map_congr_left fun J hJ => ?_
    refine idealSheafData_eq_of_forall_comap_eq (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigmaι_base_eq_univ _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_N J hJ
  · have hMc : ∀ i, (@maxContactIdeal k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) hlft
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @maxContactIdeal k _ _ (c i).W ((c i).f₁ ≫ p) (hWlft i) (A.comap (c i).f₁) μ := by
      intro i
      rw [maxContactIdeal_eq_derivIdealSheafIterate, maxContactIdeal_eq_derivIdealSheafIterate,
        ← derivIdealSheafIterate_comap k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine derivIdealSheafIterate_congr_of_eq_of_eq k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine subschemeι_comp_eq_of_forall_sigmaι_comap _ _ _ _ fun i => ?_
    rw [hMc i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).maxContact_comp
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ orderAtLeastLocus A μ, Nonempty (EtaleMaxContactComparison k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (hlft : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      orderAtLeastLocus A μ ⊆ Set.range ⇑g₁.base ∧
      orderAtLeastLocus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@maxContactIdeal k _ _ V (g₁ ≫ p) hlft (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@maxContactIdeal k _ _ V (g₁ ≫ p) hlft (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hcsS : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have hcP : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (orderAtLeastLocus A μ) := (isClosed_orderAtLeastLocus k p A μ).isCompact
  have c : ∀ x : ↥(orderAtLeastLocus A μ), EtaleMaxContactComparison k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(orderAtLeastLocus A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).etale_f₁
    have := (c x).etale_f₂
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have hsub2 : orderAtLeastLocus A μ ⊆ ⋃ x : ↥(orderAtLeastLocus A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base_f₁⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base_f₂⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(orderAtLeastLocus A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen hsub2
  refine exists_etale_maxContactIdeal_comparison_of_finite_cover p A μ N H₁ H₂
    (fun i : {x : ↥(orderAtLeastLocus A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨hxT, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, hxT⟩, hmem⟩
end FunctorialResolution.EmbeddedResolution
