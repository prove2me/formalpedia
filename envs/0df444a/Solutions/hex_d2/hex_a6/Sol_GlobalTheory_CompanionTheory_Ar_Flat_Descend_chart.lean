-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:56.463288+00:00
-- url     : https://prove2.me/submissions/01a55602-d2b1-4ad1-856d-91b4e8df2be9

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_5e.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_genMap_germ
import Theorems.hex_41.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_val_pull
import Theorems.hex_4d.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_val_algX
import Theorems.hex_b0.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_tensor_inj
import Theorems.hex_5b.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_affine_domain_gen
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_exists_frac
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RegSection_existsUnique_section
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RegSection_section_eq
import Theorems.hex_77.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_eTens_tmul
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    (X' : Scheme.{0}) [IsLocallyNoetherian X'] (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X)
    (i : Ω →+* Ω') (C : Type) [Field C] [Algebra O C] [Algebra C Ω'] (s' : X' ⟶ Spec (CommRingCat.of C))
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra K Ω] [IsScalarTower O K Ω]
    [Algebra K C] [IsScalarTower O K C] [IsDomain (Ω ⊗[K] C)]
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (hpb : IsPullback f s' s (Spec.map (CommRingCat.ofHom (algebraMap O C))))
    (h2 : ξ' ≫ s' = Spec.map (CommRingCat.ofHom (algebraMap C Ω')))
    (hdom : Dominates ξ' ξ f i) (hg : IsCptGen ξ) (hg' : IsCptGen ξ')
    (φ : Ω ⊗[K] C →+* Ω') (hφ : ∀ a c, φ (a ⊗ₜ[K] c) = i a * algebraMap C Ω' c)
    (W : X.Opens) (hW : IsAffineOpen W) (hWZ : ∀ q ∈ W, genPt ξ ⤳ q) (hne : genPt ξ ∈ W) :
    (∀ q' : X', f q' ∈ W → genPt ξ' ⤳ q') ∧ Function.Injective φ ∧
      ∀ a' : Ω', (∀ q' : Cpt ξ', f q'.1 ∈ W → a' ∈ regAt ξ' q') → ∃ x : Ω ⊗[K] C, φ x = a' ∧
        x ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ (a : Ω) (c : C),
          (∀ p : Cpt ξ, p.1 ∈ W → a ∈ regAt ξ p) ∧ z = a ⊗ₜ[K] c} := by
  classical
  letI : Algebra O Γ(X, W) := (algX s W).toAlgebra
  let W' : X'.Opens := f ⁻¹ᵁ W ⊓ s' ⁻¹ᵁ ⊤
  have hmemW' : ∀ q' : X', q' ∈ W' ↔ f q' ∈ W := fun q' => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hWW' : W' = f ⁻¹ᵁ W := by
    ext q'
    exact (hmemW' q').trans Iff.rfl
  haveI : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  have hW' : IsAffineOpen W' := by
    rw [hWW']
    exact hW.preimage f
  have hne' : genPt ξ' ∈ W' := by
    rw [hmemW']
    have : f (genPt ξ') = genPt ξ := hdom.map_genPt
    rw [this]
    exact hne
  have hvinj : Function.Injective (val ξ W hne) := by
    intro a b hab
    refine RegSection.section_eq hg W hWZ a b fun q hq => ?_
    rw [genMap_germ ξ W ⟨q, hWZ q hq⟩ hq, genMap_germ ξ W ⟨q, hWZ q hq⟩ hq]
    exact hab
  let evA : Γ(X, W) →ₐ[O] Ω :=
    { toRingHom := val ξ W hne
      commutes' := fun o => val_algX h1 W hne o }
  obtain ⟨ι, hιinj, hι⟩ := tensor_inj (K := K) (C := C) evA hvinj
  let E := eTens s s' f hpb W hW
  haveI : IsDomain (Γ(X, W) ⊗[O] C) := hιinj.isDomain ι
  haveI : IsDomain Γ(X', W') := E.symm.injective.isDomain (E.symm : Γ(X', W') →+* Γ(X, W) ⊗[O] C)
  obtain ⟨hspec, hvinj'⟩ := affine_domain_gen ξ' hg' W' hW' hne'
  have hvE : ∀ z : Γ(X, W) ⊗[O] C, val ξ' W' hne' (E z) = φ (ι z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero E, map_zero (val ξ' W' hne'), map_zero ι, map_zero φ]
    | tmul b c =>
      rw [hι, hφ, show E (b ⊗ₜ[O] c) = _ from eTens_tmul s s' f hpb W hW b c, map_mul,
        val_pull hdom W W' inf_le_left hne hne', val_algX h2]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  have hφs : ∀ (a : Ω) (z : Ω ⊗[K] C), φ (a • z) = i a * φ z := by
    intro a z
    rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, hφ]
    simp
  have hcl : ∀ z, ι z ∈ AddSubmonoid.closure {z : Ω ⊗[K] C | ∃ (a : Ω) (c : C),
      (∀ p : Cpt ξ, p.1 ∈ W → a ∈ regAt ξ p) ∧ z = a ⊗ₜ[K] c} := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul b c =>
      refine AddSubmonoid.subset_closure ⟨val ξ W hne b, c, fun p hp => ?_, hι b c⟩
      exact ⟨_, genMap_germ ξ W p hp b⟩
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  refine ⟨fun q' hq => hspec q' ((hmemW' q').2 hq), ?_, fun a' ha' => ?_⟩
  · have key : ∀ x : Ω ⊗[K] C, ∃ b : Γ(X, W), val ξ W hne b ≠ 0 ∧ ∃ z, ι z = val ξ W hne b • x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨1, by simp, 0, by simp⟩
      | tmul a c =>
        obtain ⟨b₁, b₂, h0, h⟩ := exists_frac ξ hg W hW hne a
        refine ⟨b₂, h0, b₁ ⊗ₜ[O] c, ?_⟩
        rw [hι, TensorProduct.smul_tmul', smul_eq_mul, mul_comm, h]
        rfl
      | add u v hu hv =>
        obtain ⟨b₁, h₁, z₁, e₁⟩ := hu
        obtain ⟨b₂, h₂, z₂, e₂⟩ := hv
        refine ⟨b₁ * b₂, by simpa [h₁, h₂] using mul_ne_zero h₁ h₂, (b₂ ⊗ₜ[O] (1 : C)) * z₁ + (b₁ ⊗ₜ[O] (1 : C)) * z₂, ?_⟩
        have hb : ∀ (b : Γ(X, W)) (z), ι ((b ⊗ₜ[O] (1 : C)) * z) = val ξ W hne b • ι z := by
          intro b z
          rw [map_mul, hι, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
          rfl
        rw [map_add, hb, hb, e₁, e₂, map_mul, smul_add, smul_smul, smul_smul, mul_comm (val ξ W hne b₁)]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, hb, z, hz⟩ := key x
    have h0 : val ξ' W' hne' (E z) = val ξ' W' hne' 0 := by
      rw [hvE, hz, hφs, hx, mul_zero, map_zero]
    have hz0 : z = 0 := E.injective ((hvinj' h0).trans (map_zero E).symm)
    rw [hz0, map_zero] at hz
    exact (smul_eq_zero.1 hz.symm).resolve_left hb
  · have hU : ∀ q ∈ W', genPt ξ' ⤳ q := hspec
    obtain ⟨g, hg₁, -⟩ := RegSection.existsUnique_section X' Ω' ξ' hg' W' hU a' ⟨_, hne'⟩
      (fun q hq => ha' ⟨q, hU q hq⟩ ((hmemW' q).1 hq))
    obtain ⟨z, rfl⟩ := E.surjective g
    refine ⟨ι z, ?_, hcl z⟩
    rw [← hvE, ← hg₁ _ hne', genMap_germ ξ' W' ⟨genPt ξ', hU _ hne'⟩ hne']
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
