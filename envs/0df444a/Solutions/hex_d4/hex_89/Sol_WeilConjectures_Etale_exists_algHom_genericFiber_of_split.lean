-- Prove2me | solution 1 for WeilConjectures.Etale.exists_algHom_genericFiber_of_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:05.117156+00:00
-- url     : https://prove2.me/submissions/87f61701-6819-4ba8-966d-38ee32e7ac9b

import Mathlib
import Theorems.hex_e1.hex_82.Thm_WeilConjectures_Etale_exists_section_of_henselian_origin_isTrivial
import Theorems.hex_44.hex_7c.Thm_WeilConjectures_Etale_nonempty_split_levelZero_of_generic_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_algHom_genericFiber_of_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open scoped TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations FiniteFields.Etale

namespace WeilConjectures.Etale

/-- A cover split at level zero has a generic section -/
theorem _root_.solution
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (C : Type) [CommRing C] [Algebra (henselianOrigin A) C] [Module.Finite (henselianOrigin A) C]
    [Algebra.FinitePresentation (henselianOrigin A) C]
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A) C))) ⟨Q, hQ⟩ ∈
        originalOpen A V → Algebra.IsEtaleAt (henselianOrigin A) Q)
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F] [Algebra (henselianOrigin A) F]
    [IsScalarTower A (henselianOrigin A) F]
    (hker : henselianPowerIdeal A (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin A) F))
    (r : ℕ) (hr : r ≠ 0) (hsplit : Nonempty ((F ⊗[henselianOrigin A] C) ≃ₐ[F] (Fin r → F))) :
    Nonempty (C →ₐ[henselianOrigin A] henselianOrigin A ⊗[A] F) := by
  classical
  set hO := henselianOrigin A
  set O := originalOpen A V
  set f := Spec.map (CommRingCat.ofHom (algebraMap hO C))

  have hV0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ V := by
    by_contra h
    have h2 := hV _ h
    rw [Ideal.height_bot] at h2
    exact absurd h2 (by norm_num)

  have hbot : ∀ (J : Ideal F) [J.IsPrime], J.comap (algebraMap A F) = ⊥ := by
    intro J hJ
    have hJ0 : J = ⊥ := (Ideal.eq_bot_or_top J).resolve_right hJ.ne_top
    rw [hJ0, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective A F)]
  have hmem : ∀ p : PrimeSpectrum hO, p.asIdeal.comap (algebraMap A hO) = ⊥ → p ∈ O := by
    intro p hPA
    change PrimeSpectrum.comap (algebraMap A hO) p ∈ V
    convert hV0
    exact hPA
  obtain ⟨hfin, hE, h0⟩ := nonempty_split_levelZero_of_generic_split A V hV0 C het F hker r hsplit

  obtain ⟨eF⟩ := hsplit
  haveI : NeZero r := ⟨hr⟩
  haveI : Nontrivial (F ⊗[hO] C) := eF.toEquiv.nontrivial
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (F ⊗[hO] C)
  let Q : Ideal C := P.comap (Algebra.TensorProduct.includeRight : C →ₐ[hO] F ⊗[hO] C)
  haveI hQ : Q.IsPrime := Ideal.comap_isPrime _ P
  have hxO : f ⟨Q, hQ⟩ ∈ O := by
    apply hmem
    have hJ := hbot (P.comap (Algebra.TensorProduct.includeLeft (R := hO) (S := hO) (A := F)
      (B := C)))
    ext a
    rw [← SetLike.ext_iff.mp hJ a]
    simp only [Ideal.mem_comap, Q]
    change Algebra.TensorProduct.includeRight (algebraMap hO C (algebraMap A hO a)) ∈ P ↔
      Algebra.TensorProduct.includeLeft (R := hO) (S := hO) (B := C) (algebraMap A F a) ∈ P
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A hO F, AlgHom.commutes]
  haveI : Nonempty (f ⁻¹ᵁ O).toScheme := ⟨⟨⟨Q, hQ⟩, hxO⟩⟩
  haveI := hfin
  haveI := hE
  obtain ⟨s, hs⟩ := exists_section_of_henselian_origin_isTrivial A V hV (f ∣_ O) r h0

  let g := Spec.map (CommRingCat.ofHom (algebraMap hO (hO ⊗[A] F)))
  have hrange : Set.range g ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    apply hmem
    have hx : x.asIdeal.IsPrime := x.isPrime
    have hJ := @hbot (x.asIdeal.comap (Algebra.TensorProduct.includeRight (R := A) (A := hO)
      (B := F))) (Ideal.comap_isPrime _ _)
    ext a
    rw [← SetLike.ext_iff.mp hJ a]
    simp only [Ideal.mem_comap]
    change algebraMap hO (hO ⊗[A] F) (algebraMap A hO a) ∈ x.asIdeal ↔
      Algebra.TensorProduct.includeRight (algebraMap A F a) ∈ x.asIdeal
    rw [AlgHom.commutes]
    rfl
  let g' := IsOpenImmersion.lift O.ι g hrange
  let ν := g' ≫ s ≫ (f ⁻¹ᵁ O).ι
  let φ : CommRingCat.of C ⟶ CommRingCat.of (hO ⊗[A] F) := Spec.preimage ν
  have hφ : CommRingCat.ofHom (algebraMap hO C) ≫ φ =
      CommRingCat.ofHom (algebraMap hO (hO ⊗[A] F)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change (g' ≫ s ≫ (f ⁻¹ᵁ O).ι) ≫ f = g
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, reassoc_of% hs]
    exact IsOpenImmersion.lift_fac _ _ _
  exact ⟨{ φ.hom with
    commutes' := fun z => congrArg (fun u => u.hom z) hφ }⟩

end WeilConjectures.Etale
end

end
