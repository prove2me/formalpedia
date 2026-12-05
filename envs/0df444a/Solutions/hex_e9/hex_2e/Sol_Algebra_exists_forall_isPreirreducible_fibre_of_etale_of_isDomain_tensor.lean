-- Prove2me | solution 1 for Algebra.exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:36.078286+00:00
-- url     : https://prove2.me/submissions/a1f18e48-f480-4345-8eb3-862bf0a64d6c

import Mathlib
import Theorems.hex_a7.hex_da.Thm_Algebra_FiniteType_exists_algEquiv_localization_away_of_fractionRing
import Theorems.hex_aa.hex_65.Thm_Algebra_exists_primitive_of_etale_aeval
import Theorems.hex_1c.hex_80.Thm_Algebra_isDomain_algebraicClosure_tensor_of_isFractionRing
import Theorems.hex_6e.hex_91.Thm_Algebra_isDomain_and_injective_of_isDomain_algebraicClosure_tensor
import Theorems.hex_0c.hex_c4.Thm_IntermediateField_exists_aeval_div_of_adjoin_range_eq_top
import Theorems.hex_e0.hex_d0.Thm_MvPolynomial_exists_irreducible_algebraicClosure_and_saturation
import Theorems.hex_58.hex_e5.Thm_MvPolynomial_exists_le_of_irreducible_map_fibre
import Theorems.hex_1c.hex_28.Thm_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open TensorProduct

private lemma q16oic_preirr {X : Type} [TopologicalSpace X] (T : Set X) (g : X) (hg : g ∈ T)
    (h : ∀ z ∈ T, g ⤳ z) : IsPreirreducible T := by
  have hcl : closure T = closure {g} := by
    refine subset_antisymm (closure_minimal (fun z hz => specializes_iff_mem_closure.mp (h z hz))
      isClosed_closure) (closure_mono (Set.singleton_subset_iff.mpr hg))
  rw [← isPreirreducible_iff_closure, hcl, isPreirreducible_iff_closure]
  exact isPreirreducible_singleton

/-- Irreducible fibres over an open of the base, on an étale chart -/
theorem _root_.solution
    {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.aeval (R := A) t).toRingHom.Etale)
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ ∀ p : PrimeSpectrum A, a ∉ p.asIdeal →
      IsPreirreducible {Q : PrimeSpectrum B | PrimeSpectrum.comap (algebraMap A B) Q = p ∧
        b ∉ Q.asIdeal} := by
  classical

  let ψ : MvPolynomial (Fin d) A →+* B := (MvPolynomial.aeval t).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) A) B := ψ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) A) B := ht
  have : IsScalarTower A (MvPolynomial (Fin d) A) B :=
    IsScalarTower.of_algebraMap_eq fun a => (MvPolynomial.aeval_C t a).symm
  have : Module.Flat A B := Module.Flat.trans A (MvPolynomial (Fin d) A) B
  obtain ⟨hBdom, hAB⟩ := Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor hdom
  have : Algebra.FiniteType A B := Algebra.FiniteType.trans (S := MvPolynomial (Fin d) A) inferInstance
    inferInstance

  have hAL : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B _).comp hAB
  have : FaithfulSMul A (FractionRing B) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hAL
  let _ : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  let tL : Fin d → FractionRing B := fun i => algebraMap B (FractionRing B) (t i)
  obtain ⟨hind, α, hαQ, hgen⟩ :=
    Algebra.exists_primitive_of_etale_aeval (K := FractionRing A) (L := FractionRing B) t ht
  have hdomL := Algebra.isDomain_algebraicClosure_tensor_of_isFractionRing (L := FractionRing B) hdom
  obtain ⟨P, a₁, ha₁, hPirr, hIdem, hsat⟩ :=
    MvPolynomial.exists_irreducible_algebraicClosure_and_saturation tL hind α hαQ hdomL
  obtain ⟨c, hc0, hc⟩ :=
    MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure P hPirr

  let ev : MvPolynomial (Fin (d + 1)) A →ₐ[A] FractionRing B := MvPolynomial.aeval (Fin.cons α tL)
  let I := RingHom.ker ev
  have : I.IsPrime := RingHom.ker_isPrime _
  let κ : (MvPolynomial (Fin (d + 1)) A ⧸ I) →ₐ[A] FractionRing B := Ideal.kerLiftAlg ev
  have hκ : Function.Injective κ := Ideal.kerLiftAlg_injective ev
  let _ : Algebra (MvPolynomial (Fin (d + 1)) A ⧸ I) (FractionRing B) := κ.toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin (d + 1)) A ⧸ I) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun a => (κ.commutes a).symm
  have hgen' : IntermediateField.adjoin (FractionRing A)
      (Set.range (Fin.cons α tL : Fin (d + 1) → FractionRing B)) = ⊤ := by
    rw [Fin.range_cons]
    exact hgen
  have hfrac : IsFractionRing (MvPolynomial (Fin (d + 1)) A ⧸ I) (FractionRing B) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · refine IsUnit.mk0 _ ?_
      intro h0
      exact nonZeroDivisors.ne_zero y.2 (hκ (h0.trans (map_zero κ).symm))
    · obtain ⟨u, v, hv, huv⟩ := IntermediateField.exists_aeval_div_of_adjoin_range_eq_top
        (A := A) (K := FractionRing A) _ hgen' z
      have hv' : Ideal.Quotient.mk I v ∈ nonZeroDivisors (MvPolynomial (Fin (d + 1)) A ⧸ I) := by
        refine mem_nonZeroDivisors_of_ne_zero fun h0 => hv ?_
        have := congrArg κ h0
        rwa [map_zero, show κ (Ideal.Quotient.mk I v) = ev v from Ideal.kerLiftAlg_mk ev v] at this
      refine ⟨⟨Ideal.Quotient.mk I u, ⟨_, hv'⟩⟩, ?_⟩
      show z * κ (Ideal.Quotient.mk I v) = κ (Ideal.Quotient.mk I u)
      rw [Ideal.kerLiftAlg_mk, Ideal.kerLiftAlg_mk]
      exact huv
    · exact ⟨1, by rw [hκ hxy]⟩
  have : IsDomain (MvPolynomial (Fin (d + 1)) A ⧸ I) := Ideal.Quotient.isDomain I
  have := hfrac
  let e : FractionRing B ≃ₐ[A] FractionRing (MvPolynomial (Fin (d + 1)) A ⧸ I) :=
    ((IsLocalization.algEquiv (nonZeroDivisors (MvPolynomial (Fin (d + 1)) A ⧸ I))
      (FractionRing (MvPolynomial (Fin (d + 1)) A ⧸ I)) (FractionRing B)).restrictScalars A).symm
  obtain ⟨b, b', hb, hb', ⟨φ⟩⟩ := Algebra.FiniteType.exists_algEquiv_localization_away_of_fractionRing e
  refine ⟨a₁ * c, b, mul_ne_zero ha₁ hc0, hb, fun p hp => ?_⟩

  have hsat' : ∀ Q ∈ I, MvPolynomial.C a₁ * Q ∈ Ideal.span {P} := fun Q hQ => hsat Q hQ
  obtain ⟨𝔮, hI𝔮, h𝔮p, h𝔮min⟩ := MvPolynomial.exists_le_of_irreducible_map_fibre P I a₁ c hsat' hIdem
    (fun E _ φ hφ => hc E φ hφ) p hp

  let g : MvPolynomial (Fin (d + 1)) A →+* Localization.Away b' :=
    (algebraMap (MvPolynomial (Fin (d + 1)) A ⧸ I) (Localization.Away b')).comp (Ideal.Quotient.mk I)
  let Θ := PrimeSpectrum.comap g
  have hΘemb : Topology.IsEmbedding Θ := by
    have h1 := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).isEmbedding
    have h2 := (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away b') b').isEmbedding
    have : Θ = PrimeSpectrum.comap (Ideal.Quotient.mk I) ∘
        PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin (d + 1)) A ⧸ I) (Localization.Away b')) := by
      funext x
      rfl
    rw [this]
    exact h1.comp h2
  have hgC : g.comp MvPolynomial.C = algebraMap A (Localization.Away b') := by
    ext a
    show algebraMap _ (Localization.Away b') (Ideal.Quotient.mk I (MvPolynomial.C a)) = _
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin (d + 1)) A ⧸ I) (Localization.Away b')]
    rfl
  have hcompA : ∀ Q : PrimeSpectrum (Localization.Away b'),
      PrimeSpectrum.comap MvPolynomial.C (Θ Q) = PrimeSpectrum.comap (algebraMap A _) Q := by
    intro Q
    rw [← hgC]
    rfl
  have hφA : ∀ Q : PrimeSpectrum (Localization.Away b'),
      PrimeSpectrum.comap (algebraMap A (Localization.Away b)) (PrimeSpectrum.comap φ.toRingHom Q) =
        PrimeSpectrum.comap (algebraMap A (Localization.Away b')) Q := by
    intro Q
    ext x
    simp [PrimeSpectrum.comap_asIdeal]
  let T₂ := {Q : PrimeSpectrum (Localization.Away b') |
    PrimeSpectrum.comap (algebraMap A (Localization.Away b')) Q = p}
  have hT₂ : IsPreirreducible T₂ := by
    by_cases hne : T₂.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isPreirreducible_empty
    obtain ⟨Q₀, hQ₀⟩ := hne
    have hI : ∀ Q : PrimeSpectrum (Localization.Away b'), I ≤ (Θ Q).asIdeal := by
      intro Q x hx
      show g x ∈ Q.asIdeal
      simp [g, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    have h𝔮Θ : 𝔮 ≤ Θ Q₀ := h𝔮min _ (hI Q₀) ((hcompA Q₀).trans hQ₀)
    have hb'𝔮 : 𝔮 ∈ Set.range Θ := by
      have hr : Set.range Θ = PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
          Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin (d + 1)) A ⧸ I)
            (Localization.Away b'))) := by
        rw [← Set.range_comp]
        rfl
      rw [hr, PrimeSpectrum.localization_away_comap_range (Localization.Away b') b']
      obtain ⟨𝔭, rfl⟩ : 𝔮 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
        rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
        exact hI𝔮
      refine ⟨𝔭, ?_, rfl⟩
      intro hb'𝔭
      have hQ₀b : algebraMap _ (Localization.Away b') b' ∈ Q₀.asIdeal := by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b'
        have : y ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk I) 𝔭).asIdeal := hb'𝔭
        exact h𝔮Θ this
      exact Q₀.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ hQ₀b
        (IsLocalization.map_units (Localization.Away b') ⟨b', Submonoid.mem_powers b'⟩)))
    obtain ⟨g₀, hg₀⟩ := hb'𝔮
    refine q16oic_preirr T₂ g₀ ?_ ?_
    · show _ = p
      rw [← hcompA, hg₀, h𝔮p]
    · intro z hz
      rw [← hΘemb.toIsInducing.specializes_iff, hg₀, ← PrimeSpectrum.le_iff_specializes]
      exact h𝔮min _ (hI z) ((hcompA z).trans hz)

  let πB := PrimeSpectrum.comap (algebraMap B (Localization.Away b))
  let φs := PrimeSpectrum.comap φ.toRingHom
  have hT : {Q : PrimeSpectrum B | PrimeSpectrum.comap (algebraMap A B) Q = p ∧ b ∉ Q.asIdeal} =
      πB '' (φs '' T₂) := by
    ext Q
    constructor
    · rintro ⟨hQp, hQb⟩
      have hQr : Q ∈ Set.range πB := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away b) b]
        exact hQb
      obtain ⟨Q₁, rfl⟩ := hQr
      refine ⟨Q₁, ⟨PrimeSpectrum.comap φ.symm.toRingHom Q₁, ?_, ?_⟩, rfl⟩
      · show _ = p
        rw [← hφA, ← hQp]
        ext x
        simp [πB, PrimeSpectrum.comap_asIdeal, IsScalarTower.algebraMap_apply A B (Localization.Away b)]
      · ext x
        simp [φs, PrimeSpectrum.comap_asIdeal]
    · rintro ⟨_, ⟨Q₂, hQ₂, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hQ₂, ← hφA]
        ext x
        simp [πB, PrimeSpectrum.comap_asIdeal, IsScalarTower.algebraMap_apply A B (Localization.Away b)]
        rfl
      · intro hbQ
        have : algebraMap B (Localization.Away b) b ∈ (φs Q₂).asIdeal := hbQ
        exact (φs Q₂).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this
          (IsLocalization.map_units (Localization.Away b) ⟨b, Submonoid.mem_powers b⟩))
  rw [hT]
  exact (hT₂.image _ (PrimeSpectrum.continuous_comap _).continuousOn).image _
    (PrimeSpectrum.continuous_comap _).continuousOn

end
