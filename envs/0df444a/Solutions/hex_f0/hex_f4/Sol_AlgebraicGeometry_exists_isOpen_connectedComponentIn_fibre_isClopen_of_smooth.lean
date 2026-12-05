-- Prove2me | solution 1 for AlgebraicGeometry.exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:57:56.095178+00:00
-- url     : https://prove2.me/submissions/f7644730-f3a0-43b1-b29c-138e47fe9076

import Mathlib
import Theorems.hex_48.hex_7c.Thm_AlgebraicGeometry_exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
import Theorems.hex_24.hex_0a.Thm_AlgebraicGeometry_mem_connectedComponentIn_fibre_pullback_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ is open and closed over an open of each closure -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ O : Set X, IsOpen O ∧ ∃ C : Set X, IsClosed C ∧
      ∀ x : X, f x ∈ V ∩ closure {y} →
        (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ O) ∧
          (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ C) := by
  classical

  obtain ⟨_, ⟨S₀, hS₀m, rfl⟩, hyS₀, -⟩ := (Y.isBasis_affineOpens).exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have hS₀ : IsAffineOpen S₀ := hS₀m
  have : IsNoetherianRing Γ(Y, S₀) := IsLocallyNoetherian.component_noetherian ⟨S₀, hS₀⟩
  obtain ⟨q, hq⟩ : y ∈ Set.range hS₀.fromSpec := by rw [hS₀.range_fromSpec]; exact hyS₀
  let 𝔭 := q.asIdeal
  have : 𝔭.IsPrime := q.isPrime
  have : IsDomain (Γ(Y, S₀) ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  let mk : Γ(Y, S₀) ⟶ CommRingCat.of (Γ(Y, S₀) ⧸ 𝔭) := CommRingCat.ofHom (Ideal.Quotient.mk 𝔭)
  have : IsClosedImmersion (Spec.map mk) :=
    IsClosedImmersion.spec_of_surjective mk Ideal.Quotient.mk_surjective
  let g : Spec (.of (Γ(Y, S₀) ⧸ 𝔭)) ⟶ Y := Spec.map mk ≫ hS₀.fromSpec
  have hgemb : Topology.IsEmbedding g := g.isEmbedding
  let η : Spec (.of (Γ(Y, S₀) ⧸ 𝔭)) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgη : g η = y := by
    rw [← hq]
    show hS₀.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk 𝔭) η) = _
    congr 1
    refine PrimeSpectrum.ext ?_
    show Ideal.comap (Ideal.Quotient.mk 𝔭) ⊥ = 𝔭
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

  have hrange : ∀ z ∈ (S₀ : Set Y), z ∈ closure {y} → z ∈ Set.range g := by
    intro z hz hzy
    obtain ⟨q', rfl⟩ : z ∈ Set.range hS₀.fromSpec := by rw [hS₀.range_fromSpec]; exact hz
    have hsp : q ⤳ q' := by
      rw [← hS₀.fromSpec.isEmbedding.toIsInducing.specializes_iff, hq]
      exact specializes_iff_mem_closure.mpr hzy
    have hle : 𝔭 ≤ q'.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp
    have hq'r : q' ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk 𝔭)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact hle
    obtain ⟨Q, hQ⟩ := hq'r
    exact ⟨Q, show hS₀.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk 𝔭) Q) = _ by rw [hQ]⟩

  have hσw : (g ≫ σ) ≫ f = 𝟙 _ ≫ g := by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]
  obtain ⟨a, ha, O', hO', C', hC', hX'⟩ := AlgebraicGeometry.exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
    (pullback.snd f g) (pullback.lift (g ≫ σ) (𝟙 _) hσw) (pullback.lift_snd _ _ _)
  have hfemb : Topology.IsEmbedding (pullback.fst f g) := (pullback.fst f g).isEmbedding
  obtain ⟨O, hO, hOeq⟩ := hfemb.toIsInducing.isOpen_iff.mp hO'
  obtain ⟨C, hC, hCeq⟩ := hfemb.toIsInducing.isClosed_iff.mp hC'

  have hDa : IsOpen {p : Spec (.of (Γ(Y, S₀) ⧸ 𝔭)) | a ∉ p.asIdeal} :=
    (PrimeSpectrum.basicOpen a).isOpen
  obtain ⟨V₁, hV₁, hV₁eq⟩ := hgemb.toIsInducing.isOpen_iff.mp hDa
  refine ⟨V₁ ∩ S₀, hV₁.inter S₀.isOpen, ⟨?_, hyS₀⟩, O, hO, C, hC, ?_⟩
  · have : η ∈ g ⁻¹' V₁ := by
      rw [hV₁eq]
      show a ∉ (⊥ : Ideal _)
      simpa using ha
    rw [← hgη]
    exact this
  rintro x ⟨⟨hxV, hxS⟩, hxy⟩
  obtain ⟨p, hp⟩ := hrange (f x) hxS hxy
  have hpa : a ∉ p.asIdeal := by
    have : p ∈ g ⁻¹' V₁ := by show g p ∈ V₁; rw [hp]; exact hxV
    rw [hV₁eq] at this
    exact this
  obtain ⟨x', hx'1, hx'2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x p hp.symm
  have hb := AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff f σ hσ g x'
  rw [hx'1] at hb
  have hX'x := hX' x' (by rw [hx'2]; exact hpa)
  rw [← hb]
  refine ⟨hX'x.1.trans ?_, hX'x.2.trans ?_⟩
  · rw [← hOeq]
    show pullback.fst f g x' ∈ O ↔ x ∈ O
    rw [hx'1]
  · rw [← hCeq]
    show pullback.fst f g x' ∈ C ↔ x ∈ C
    rw [hx'1]

end
