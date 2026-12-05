-- Prove2me | solution 1 for Algebra.finite_etale_equiv_pi_of_isSepClosed_residue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:45.229959+00:00
-- url     : https://prove2.me/submissions/fdd577e6-5b87-41c9-9d88-9a83bbe9cbb0

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.finite_etale_equiv_pi_of_isSepClosed_residue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace Algebra

namespace HenselianResidueLifting
open Polynomial IsLocalRing TensorProduct

section Pair
variable {A : Type u} [portRingA : CommRing A] {I : Ideal A}

private theorem eq_of_isIdempotentElem_of_mk_eq (hI : I ≤ Ideal.jacobson ⊥) {e₁ e₂ : A}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (h : Ideal.Quotient.mk I e₁ = Ideal.Quotient.mk I e₂) : e₁ = e₂ := by
  have hx : e₁ - e₂ ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.mp h)
  have hu : IsUnit ((e₁ - e₂) * (-(e₁ - e₂)) + 1) := (Ideal.mem_jacobson_bot.mp hx) _
  have h₁' : e₁ * e₁ = e₁ := h₁
  have h₂' : e₂ * e₂ = e₂ := h₂
  have hcube : (e₁ - e₂) * ((e₁ - e₂) * (-(e₁ - e₂)) + 1) = 0 := by
    linear_combination (-(e₁ + 1 - 3 * e₂)) * h₁' + (-(3 * e₁ - e₂ - 1)) * h₂'
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp hcube)

private lemma aeval_mk (p : A[X]) (a : A) :
    aeval (Ideal.Quotient.mk I a) p = Ideal.Quotient.mk I (p.eval a) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_algHom_apply, coe_aeval_eq_eval]

private theorem exists_lift_of_standardEtalePair [portInst1 : HenselianRing A I]
    (P : StandardEtalePair A) (σ : P.Ring →ₐ[A] A ⧸ I) :
    ∃ τ : P.Ring →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp τ = σ := by
  have hx : P.HasMap (σ P.X) := StandardEtalePair.hasMap_X.map σ
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (σ P.X)
  rw [← ha₀] at hx
  have hf : P.f.eval a₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_mk]
    exact hx.1
  have hf' : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    rw [← aeval_mk]
    exact hx.isUnit_derivative_f
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hf hf'
  have hmk : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a₀ := Ideal.Quotient.eq.mpr haI
  have hg : IsUnit (aeval a P.g) := by
    letI portQuotientLocalHom : IsLocalHom (Ideal.Quotient.mk I) :=
      isLocalHom_of_le_jacobson_bot I HenselianRing.jac
    refine IsUnit.of_map (Ideal.Quotient.mk I) _ ?_
    rw [coe_aeval_eq_eval, ← aeval_mk, hmk]
    exact hx.2
  have hP : P.HasMap a := ⟨by rw [coe_aeval_eq_eval]; exact ha, hg⟩
  refine ⟨P.lift a hP, StandardEtalePair.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X, Ideal.Quotient.mkₐ_eq_mk, hmk, ha₀]

private theorem exists_lift_of_isStandardEtale [portInst2 : HenselianRing A I] {B : Type u} [portInst3 : CommRing B] [portInst4 : Algebra A B]
    [portInst5 : Algebra.IsStandardEtale A B] (σ : B →ₐ[A] A ⧸ I) :
    ∃ τ : B →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp τ = σ := by
  let P : StandardEtalePresentation A B :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let e := P.equivRing
  obtain ⟨τ₀, hτ₀⟩ := exists_lift_of_standardEtalePair P.P (σ.comp e.symm.toAlgHom)
  refine ⟨τ₀.comp e.toAlgHom, AlgHom.ext fun b ↦ ?_⟩
  have := congrArg (fun φ : P.P.Ring →ₐ[A] A ⧸ I ↦ φ (e b)) hτ₀
  simpa using this

private theorem exists_lift_of_isUnit [portInst6 : HenselianRing A I] {A' : Type u} [portInst7 : CommRing A'] [portInst8 : Algebra A A']
    (σ : A' →ₐ[A] A ⧸ I) (f : A') (hf : IsUnit (σ f))
    [portInst9 : Algebra.IsStandardEtale A (Localization.Away f)] :
    ∃ τ : A' →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp τ = σ := by
  let σ' : Localization.Away f →ₐ[A] A ⧸ I :=
    { IsLocalization.Away.lift f (g := σ.toRingHom) hf with
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply A A' (Localization.Away f)]
        exact (IsLocalization.Away.lift_eq f hf _).trans (σ.commutes a) }
  obtain ⟨τ', hτ'⟩ := exists_lift_of_isStandardEtale σ'
  refine ⟨τ'.comp (IsScalarTower.toAlgHom A A' (Localization.Away f)), AlgHom.ext fun x ↦ ?_⟩
  have := congrArg (fun φ : Localization.Away f →ₐ[A] A ⧸ I ↦
    φ (algebraMap A' (Localization.Away f) x)) hτ'
  simp only [AlgHom.comp_apply] at this ⊢
  rw [IsScalarTower.coe_toAlgHom', this]
  exact IsLocalization.Away.lift_eq f hf x

private lemma isEtaleAt_of_etale {A' : Type u} [portInst10 : CommRing A'] [portInst11 : Algebra A A'] [portInst12 : Algebra.Etale A A']
    (Q : Ideal A') [portInst13 : Q.IsPrime] : Algebra.IsEtaleAt A Q :=
  letI portLocal14 : Algebra.FormallyEtale A' (Localization.AtPrime Q) :=
    .of_isLocalization Q.primeCompl
  Algebra.FormallyEtale.comp A A' (Localization.AtPrime Q)

private theorem exists_lift_of_isLocalRing [portInst15 : HenselianRing A I] [portInst16 : IsLocalRing (A ⧸ I)]
    {A' : Type u} [portInst17 : CommRing A'] [portInst18 : Algebra A A'] [portInst19 : Algebra.Etale A A'] (σ : A' →ₐ[A] A ⧸ I) :
    ∃ τ : A' →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp τ = σ := by
  let Q : Ideal A' := (IsLocalRing.maximalIdeal (A ⧸ I)).comap σ
  letI portLocal20 : Q.IsPrime := Ideal.comap_isPrime _ _
  letI portEtaleAt : Algebra.IsEtaleAt A Q := isEtaleAt_of_etale (A := A) Q
  obtain ⟨f, hfQ, hf⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hu : IsUnit (σ f) := by
    by_contra h
    exact hfQ ((IsLocalRing.mem_maximalIdeal _).mpr h)
  exact exists_lift_of_isUnit σ f hu

private theorem exists_isIdempotentElem_ker_eq {A' : Type u} [portInst21 : CommRing A'] [portInst22 : Algebra A A']
    [portInst23 : Algebra.Etale A A'] (τ : A' →ₐ[A] A) :
    ∃ e : A', IsIdempotentElem e ∧ RingHom.ker τ.toRingHom = Ideal.span {e} := by
  have hτ : Function.Surjective τ := fun a ↦ ⟨algebraMap A A' a, τ.commutes a⟩
  letI portSectionAlgebra : Algebra A' A := τ.toRingHom.toAlgebra
  letI portLocal24 : IsScalarTower A A' A := .of_algebraMap_eq' τ.comp_algebraMap.symm
  obtain ⟨e, he, hke⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg _ (Algebra.FinitePresentation.ker_fG_of_surjective τ hτ)).mp
      ((Algebra.FormallyEtale.iff_of_surjective (R := A') (S := A) hτ).mp
        (.of_restrictScalars (R := A)))
  exact ⟨e, he, hke.trans (Ideal.submodule_span_eq)⟩

private theorem eq_of_comp_mk_eq (hI : I ≤ Ideal.jacobson ⊥) {A' : Type u} [portInst25 : CommRing A'] [portInst26 : Algebra A A']
    [portInst27 : Algebra.Etale A A'] {τ₁ τ₂ : A' →ₐ[A] A}
    (h : (Ideal.Quotient.mkₐ A I).comp τ₁ = (Ideal.Quotient.mkₐ A I).comp τ₂) : τ₁ = τ₂ := by
  obtain ⟨e₁, he₁, hk₁⟩ := exists_isIdempotentElem_ker_eq τ₁
  obtain ⟨e₂, he₂, hk₂⟩ := exists_isIdempotentElem_ker_eq τ₂
  have hmk : ∀ x, Ideal.Quotient.mk I (τ₁ x) = Ideal.Quotient.mk I (τ₂ x) := fun x ↦
    congrArg (fun φ : A' →ₐ[A] A ⧸ I ↦ φ x) h
  have hmem : ∀ {τ : A' →ₐ[A] A} {e : A'}, RingHom.ker τ.toRingHom = Ideal.span {e} →
      τ e = 0 := by
    intro τ e hk
    have : _ ∈ RingHom.ker _ := hk ▸ Ideal.mem_span_singleton_self _
    exact this

  have h12 : τ₁ e₂ = 0 := by
    refine eq_of_isIdempotentElem_of_mk_eq hI (he₂.map τ₁) IsIdempotentElem.zero ?_
    rw [hmk, hmem hk₂]
  have h21 : τ₂ e₁ = 0 := by
    refine eq_of_isIdempotentElem_of_mk_eq hI (he₁.map τ₂) IsIdempotentElem.zero ?_
    rw [← hmk, hmem hk₁]
  have hdvd : ∀ {τ : A' →ₐ[A] A} {e e' : A'}, IsIdempotentElem e →
      RingHom.ker τ.toRingHom = Ideal.span {e} → τ e' = 0 → e' * e = e' := by
    intro τ e e' he hk h0
    have : e' ∈ Ideal.span {e} := hk ▸ h0
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp this
    rw [mul_assoc, he.eq]
  have he : e₁ = e₂ := by
    have ha : e₂ * e₁ = e₂ := hdvd he₁ hk₁ h12
    have hb : e₁ * e₂ = e₁ := hdvd he₂ hk₂ h21
    linear_combination ha - hb
  have hk : RingHom.ker τ₁.toRingHom = RingHom.ker τ₂.toRingHom := by rw [hk₁, hk₂, he]
  refine AlgHom.ext fun x ↦ ?_
  have h1 : x - algebraMap A A' (τ₁ x) ∈ RingHom.ker τ₁.toRingHom := by
    change τ₁ (x - algebraMap A A' (τ₁ x)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [hk] at h1
  change τ₂ (x - algebraMap A A' (τ₁ x)) = 0 at h1
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h1
  exact h1.symm

end Pair

private lemma eq_zero_of_isIdempotentElem_of_mem_jacobson {C : Type u} [portInst28 : CommRing C] {x : C}
    (hx : IsIdempotentElem x) (hj : x ∈ Ideal.jacobson ⊥) : x = 0 :=
  eq_of_isIdempotentElem_of_mk_eq (I := Ideal.jacobson ⊥) le_rfl hx IsIdempotentElem.zero
    (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hj)

private lemma comap_eq_maximalIdeal {A : Type u} [portInst29 : CommRing A] [portInst30 : IsLocalRing A] {C : Type u} [portInst31 : CommRing C]
    [portInst32 : Algebra A C] [portInst33 : Algebra.IsIntegral A C] (M : Ideal C) [portInst34 : M.IsMaximal] :
    M.comap (algebraMap A C) = maximalIdeal A :=
  letI portComapMaximal : (M.comap (algebraMap A C)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) M
  IsLocalRing.eq_maximalIdeal portComapMaximal

private lemma map_maximalIdeal_le_jacobson {A : Type u} [portInst35 : CommRing A] [portInst36 : IsLocalRing A] {C : Type u}
    [portInst37 : CommRing C] [portInst38 : Algebra A C] [portInst39 : Algebra.IsIntegral A C] :
    (maximalIdeal A).map (algebraMap A C) ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have : m ∈ M.comap (algebraMap A C) := by rw [comap_eq_maximalIdeal M]; exact hm
  exact this

private lemma exists_section_comap_eq {A : Type u} [portInst40 : CommRing A] [portInst41 : HenselianLocalRing A]
    {R' : Type u} [portInst42 : CommRing R'] [portInst43 : Algebra A R'] [portInst44 : Algebra.Etale A R'] (P : Ideal R') [portInst45 : P.IsPrime]
    [portInst46 : P.LiesOver (maximalIdeal A)]
    (hbij : Function.Bijective (Ideal.ResidueField.mapₐ (maximalIdeal A) P (Algebra.ofId A R')
      (P.over_def (maximalIdeal A)))) :
    ∃ τ : R' →ₐ[A] A, (maximalIdeal A).comap τ.toRingHom = P := by
  let E₁ : (A ⧸ maximalIdeal A) ≃ₐ[A] (maximalIdeal A).ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom A _ _)
      (maximalIdeal A).bijective_algebraMap_quotient_residueField
  let E₂ := AlgEquiv.ofBijective _ hbij
  let σ : R' →ₐ[A] A ⧸ maximalIdeal A :=
    (E₁.symm.toAlgHom.comp E₂.symm.toAlgHom).comp (IsScalarTower.toAlgHom A R' P.ResidueField)
  letI portLocal47 : IsLocalRing (A ⧸ maximalIdeal A) :=
    inferInstanceAs (IsLocalRing (IsLocalRing.ResidueField A))
  obtain ⟨τ, hτ⟩ := exists_lift_of_isLocalRing σ
  refine ⟨τ, Ideal.ext fun r ↦ ?_⟩
  have h1 : Ideal.Quotient.mk _ (τ r) = σ r := congrArg (fun φ : R' →ₐ[A] _ ↦ φ r) hτ
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk _ (τ r) = 0 ↔ r ∈ P
  rw [h1, ← Ideal.ker_algebraMap_residueField P, RingHom.mem_ker]
  change E₁.symm (E₂.symm (algebraMap R' P.ResidueField r)) = 0 ↔ _
  exact (map_eq_zero_iff _ E₁.symm.injective).trans (map_eq_zero_iff _ E₂.symm.injective)

private theorem exists_completeOrthogonalIdempotents_finite {A : Type u} [portInst48 : CommRing A]
    [portInst49 : HenselianLocalRing A] (C : Type u) [portInst50 : CommRing C] [portInst51 : Algebra A C] [portInst52 : Module.Finite A C] :
    ∃ (n : ℕ) (ε : Fin n → C), CompleteOrthogonalIdempotents ε ∧
      ∀ i (M₁ M₂ : Ideal C), M₁.IsMaximal → M₂.IsMaximal → ε i ∉ M₁ → ε i ∉ M₂ → M₁ = M₂ := by
  obtain ⟨R', instR, instRA, instREtale, P, instP, instPLies, n, e, he,
    P', instPPrime, instPOver, hbij, -, H⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (R := A) (S := C)
      (maximalIdeal A)
  obtain ⟨τ, hτ⟩ := exists_section_comap_eq P hbij

  let φ : R' ⊗[A] C →ₐ[A] C :=
    Algebra.TensorProduct.lift ((Algebra.ofId A C).comp τ) (AlgHom.id A C)
      (fun _ _ ↦ Commute.all _ _)
  have hφ : Function.Surjective φ := fun c ↦ ⟨1 ⊗ₜ c, by simp [φ]⟩

  have hlies : ∀ (M : Ideal C), M.IsMaximal → (M.comap φ.toRingHom).LiesOver P := by
    intro M hM
    refine ⟨?_⟩
    rw [Ideal.under, Ideal.comap_comap, ← hτ, ← comap_eq_maximalIdeal (A := A) M,
      Ideal.comap_comap]
    congr 1
    ext r
    simp [φ, Algebra.TensorProduct.algebraMap_apply]
  have hcomp := he.map φ.toRingHom

  have hlast : φ (e (Fin.last n)) = 0 := by
    refine eq_zero_of_isIdempotentElem_of_mem_jacobson (hcomp.idem _) ?_
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hM⟩
    letI portLies : (M.comap φ.toRingHom).LiesOver P := hlies M hM
    exact (H (M.comap φ.toRingHom) inferInstance portLies).1
  refine ⟨n, fun i ↦ φ (e i.castSucc), ⟨hcomp.1.embedding Fin.castSuccEmb, ?_⟩, ?_⟩
  · have := hcomp.complete
    rw [Fin.sum_univ_castSucc] at this
    simpa [hlast] using this
  · intro i M₁ M₂ hM₁ hM₂ h₁ h₂
    have e₁ := (H (M₁.comap φ.toRingHom) inferInstance (hlies M₁ hM₁)).2 i h₁
    have e₂ := (H (M₂.comap φ.toRingHom) inferInstance (hlies M₂ hM₂)).2 i h₂
    exact Ideal.comap_injective_of_surjective φ.toRingHom hφ (e₁.trans e₂.symm)

private lemma exists_isMaximal_notMem_of_isIdempotentElem {D : Type u} [portInst53 : CommRing D] {z : D}
    (hz : IsIdempotentElem z) (hz0 : z ≠ 0) : ∃ M : Ideal D, M.IsMaximal ∧ z ∉ M := by
  have hu : ¬ IsUnit (1 - z) := fun hu ↦ hz0 (by
    have : (1 - z) * z = 0 := by rw [sub_mul, one_mul, hz.eq, sub_self]
    exact (hu.mul_right_eq_zero).mp this)
  obtain ⟨M, hM, hzM⟩ := exists_max_ideal_of_mem_nonunits hu
  refine ⟨M, hM, fun h ↦ hM.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
  have := M.add_mem hzM h
  rwa [sub_add_cancel] at this

private theorem exists_isIdempotentElem_mk_eq_of_finite {A : Type u} [portInst54 : CommRing A]
    [portInst55 : HenselianLocalRing A] {C : Type u} [portInst56 : CommRing C] [portInst57 : Algebra A C] [portInst58 : Module.Finite A C]
    (J : Ideal C) {ē : C ⧸ J} (hē : IsIdempotentElem ē) :
    ∃ e : C, IsIdempotentElem e ∧ Ideal.Quotient.mk J e = ē := by
  classical
  obtain ⟨n, ε, hε, hmax⟩ := exists_completeOrthogonalIdempotents_finite (A := A) C
  let q := Ideal.Quotient.mk J

  have key : ∀ i, ē * q (ε i) = 0 ∨ ē * q (ε i) = q (ε i) := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hqi : IsIdempotentElem (q (ε i)) := (hε.idem i).map q
    have hx : IsIdempotentElem (ē * q (ε i)) := hē.mul hqi
    have hy : IsIdempotentElem (q (ε i) - ē * q (ε i)) := by
      have : q (ε i) - ē * q (ε i) = (1 - ē) * q (ε i) := by ring
      rw [this]; exact hē.one_sub.mul hqi
    obtain ⟨M, hM, hxM⟩ := exists_isMaximal_notMem_of_isIdempotentElem hx h0
    obtain ⟨M', hM', hyM'⟩ := exists_isMaximal_notMem_of_isIdempotentElem hy (sub_ne_zero.mpr h1.symm)
    have hc : ∀ {N : Ideal (C ⧸ J)}, N.IsMaximal → ∀ {w}, w * q (ε i) ∉ N →
        ε i ∉ N.comap q := fun _ _ hw hmem ↦ hw (Ideal.mul_mem_left _ _ hmem)
    have hy' : (1 - ē) * q (ε i) ∉ M' := by
      have : q (ε i) - ē * q (ε i) = (1 - ē) * q (ε i) := by ring
      rwa [← this]
    have hMM := hmax i _ _ (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective) (hc hM hxM)
      (hc hM' hy')
    have hMM' : M = M' := Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective hMM
    subst hMM'
    have hprod : (ē * q (ε i)) * (q (ε i) - ē * q (ε i)) = 0 := by
      have h2 : q (ε i) * q (ε i) = q (ε i) := hqi.eq
      have h3 : ē * ē = ē := hē.eq
      linear_combination (-(q (ε i) * q (ε i))) * h3
    have hmem : (ē * q (ε i)) * (q (ε i) - ē * q (ε i)) ∈ M := hprod ▸ M.zero_mem
    rcases hM.isPrime.mem_or_mem hmem with h | h
    · exact hxM h
    · exact hyM' h
  let S := Finset.univ.filter fun i ↦ ē * q (ε i) = q (ε i)
  refine ⟨∑ i ∈ S, ε i, hε.1.isIdempotentElem_sum, ?_⟩
  have hsum : ē = ∑ i, ē * q (ε i) := by
    rw [← Finset.mul_sum, ← map_sum, hε.complete, map_one, mul_one]
  rw [map_sum, hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ ē * q (ε i) = q (ε i))]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬ ē * q (ε i) = q (ε i)), add_zero]
  · exact Finset.sum_congr rfl fun i hi ↦ ((Finset.mem_filter.mp hi).2).symm
  · intro i hi
    exact (key i).resolve_right (Finset.mem_filter.mp hi).2

section Finite
variable {A : Type u} [portRingA : CommRing A] [portHenselA : HenselianLocalRing A]
  {B : Type u} [portRingB : CommRing B] [portAlgebraAB : Algebra A B]
  [portFiniteAB : Module.Finite A B]

private theorem exists_root_of_finite (f : B[X]) (hf : f.Monic) (a₀ : B)
    (h₁ : f.eval a₀ ∈ (maximalIdeal A).map (algebraMap A B))
    (h₂ : IsUnit (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))
      (f.derivative.eval a₀))) :
    ∃ a : B, f.IsRoot a ∧ a - a₀ ∈ (maximalIdeal A).map (algebraMap A B) := by
  classical
  set J : Ideal B := (maximalIdeal A).map (algebraMap A B) with hJdef
  have hJ : J ≤ Ideal.jacobson ⊥ := map_maximalIdeal_le_jacobson
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨a₀, Subsingleton.elim _ _, by rw [Subsingleton.elim (a₀ - a₀) 0]; exact J.zero_mem⟩

  set d := f.natDegree with hd_def
  have hd : 1 ≤ d := by
    by_contra hcon
    have h0 : f.natDegree = 0 := by omega
    rw [hf.natDegree_eq_zero.mp h0, eval_one] at h₁
    have := (Ideal.mem_jacobson_bot.mp (hJ h₁)) (-1)
    rw [one_mul, neg_add_cancel] at this
    exact not_isUnit_zero this

  obtain ⟨g, hg⟩ : ∃ g, g = f /ₘ (X - C a₀) := ⟨_, rfl⟩
  set c := f.eval a₀ with hc
  have hfg : f = (X - C a₀) * g + C c := by
    have := modByMonic_add_div f (X - C a₀)
    rw [modByMonic_X_sub_C_eq_C_eval, ← hg] at this
    rw [← this, add_comm]
  have hgdeg : g.natDegree = d - 1 := by
    rw [hg, natDegree_divByMonic f (monic_X_sub_C a₀), natDegree_X_sub_C]
  have hgcoeff : g.coeff (d - 1) = 1 := by
    have h := congrArg (fun p ↦ p.coeff d) hfg
    have hlead : f.coeff d = 1 := hf
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hz : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hk, coeff_add, mul_comm, coeff_mul_X_sub_C, coeff_C, if_neg (by omega), hz, zero_mul,
      sub_zero, add_zero, ← hk, hlead] at h
    rw [hk, Nat.add_sub_cancel]
    exact h.symm
  have hgdeg' : g.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero]
    refine (degree_le_natDegree).trans_lt ?_
    rw [hgdeg]; exact_mod_cast (by omega : d - 1 < d)
  have hderiv : f.derivative.eval a₀ = g.eval a₀ := by
    rw [hfg]
    simp [derivative_mul]

  obtain ⟨w', hw'⟩ := h₂.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w'
  have hv : g.eval a₀ * v - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, map_mul, map_one, ← hderiv]; exact hw'

  let D := AdjoinRoot f
  let T : D := AdjoinRoot.root f
  let ι := algebraMap B D
  letI portLocal60 : Module.Finite B D := (AdjoinRoot.powerBasis' hf).finite
  letI portLocal61 : Module.Finite A D := Module.Finite.trans B D
  set JC : Ideal D := (maximalIdeal A).map (algebraMap A D) with hJCdef
  have hJC : JC = J.map ι := by
    rw [hJCdef, hJdef, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hmemι : ∀ {β : B}, β ∈ J → ι β ∈ JC := fun h ↦ hJC ▸ Ideal.mem_map_of_mem ι h
  let mk : B[X] →ₐ[B] D := aeval T
  have hfT : mk f = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmkX : mk X = T := aeval_X T
  have hmkC : ∀ β, mk (C β) = ι β := fun β ↦ by simp [mk, ι]
  set G := mk g with hG
  have hTG : (T - ι a₀) * G = - ι c := by
    have h := congrArg mk hfg
    rw [hfT, map_add, map_mul, map_sub, hmkX, hmkC, hmkC] at h
    linear_combination h.symm
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := a₀) (p := g)
  have hGh : G = ι (g.eval a₀) + (T - ι a₀) * mk h := by
    have h' := congrArg mk hh
    rw [map_sub, map_mul, map_sub, hmkX, hmkC, hmkC] at h'
    linear_combination h'

  have hidem : IsIdempotentElem (Ideal.Quotient.mk JC (ι v * G)) := by
    change _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]
    have heq : ι v * G * (ι v * G) - ι v * G =
        ι (v * (g.eval a₀ * v - 1)) * G - ι (v * v * c) * mk h := by
      simp only [map_mul, map_sub, map_one]
      have h3 : G * G = ι (g.eval a₀) * G - ι c * mk h := by
        linear_combination G * hGh + mk h * hTG
      linear_combination ι v * ι v * h3
    rw [heq]
    exact JC.sub_mem (JC.mul_mem_right _ (hmemι (J.mul_mem_left _ hv)))
      (JC.mul_mem_right _ (hmemι (J.mul_mem_left _ h₁)))
  obtain ⟨e, he, hemk⟩ := exists_isIdempotentElem_mk_eq_of_finite (A := A) JC hidem
  have he' : e - ι v * G ∈ JC := Ideal.Quotient.eq.mp hemk
  have hwJ : e * (T - ι a₀) ∈ JC := by
    have : e * (T - ι a₀) = (e - ι v * G) * (T - ι a₀) - ι (v * c) := by
      rw [map_mul]; linear_combination (ι v) * hTG
    rw [this]
    exact JC.sub_mem (JC.mul_mem_right _ he') (hmemι (J.mul_mem_left _ h₁))

  have hJCsmul : ∀ x ∈ JC, x ∈ J • (⊤ : Submodule B D) := by
    intro x hx
    rw [Ideal.smul_top_eq_map]
    rw [hJC] at hx
    exact hx

  let μ : D →ₗ[B] D := LinearMap.mulLeft B e
  let P : Submodule B D := (⊤ : Submodule B D).map μ
  let N : Submodule B D := Submodule.span B {e}
  have hPfg : P.FG := (Module.Finite.fg_top).map μ
  have hPN : P ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hPfg hJ ?_
    rintro y ⟨z, -, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    change μ (mk p) ∈ _
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a₀) (p := p)
    have hp : mk p = ι (p.eval a₀) + mk q * (T - ι a₀) := by
      have h' := congrArg mk hq
      rw [map_sub, map_mul, map_sub, hmkX, hmkC, hmkC] at h'
      linear_combination h'
    have hy : μ (mk p) = (p.eval a₀) • e + μ (mk q * (e * (T - ι a₀))) := by
      simp only [μ, LinearMap.mulLeft_apply, hp, Algebra.smul_def]
      have : e * e = e := he
      linear_combination (-(mk q * (T - ι a₀))) * this
    rw [hy]
    refine Submodule.add_mem_sup (N.smul_mem _ (Submodule.mem_span_singleton_self e)) ?_
    rw [← Submodule.map_smul'' J (⊤ : Submodule B D) μ]
    exact Submodule.mem_map_of_mem (hJCsmul _ (JC.mul_mem_left _ hwJ))

  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hPN ⟨T, trivial, rfl⟩)
  change b • e = e * T at hb

  let lam : D →ₗ[B] B := (lcoeff B (d - 1)).comp (AdjoinRoot.modByMonicHom hf)
  have hlamJ : ∀ x ∈ JC, lam x ∈ J := by
    intro x hx
    refine Submodule.smul_induction_on (hJCsmul x hx) (fun r hr y _ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact J.add_mem h₁ h₂)
    rw [map_smul, smul_eq_mul]; exact J.mul_mem_right _ hr
  have hlamG : ∀ β, lam (ι β * G) = β := by
    intro β
    have : ι β * G = AdjoinRoot.mk f (C β * g) := by
      rw [← AdjoinRoot.aeval_eq, map_mul]
      change ι β * G = mk (C β) * mk g
      rw [hmkC]
    have hdeg : (C β * g).degree < f.degree := by
      rw [← smul_eq_C_mul]; exact (degree_smul_le β g).trans_lt hgdeg'
    change lcoeff B (d - 1) (AdjoinRoot.modByMonicHom hf (ι β * G)) = β
    rw [this, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr hdeg]
    simp [coeff_C_mul, hgcoeff]

  have hL : ∀ β : B, ι β * e ∈ JC → β ∈ J := by
    intro β hβ
    have h1 : ι (β * v) * G ∈ JC := by
      have : ι (β * v) * G = ι β * e - ι β * (e - ι v * G) := by rw [map_mul]; ring
      rw [this]; exact JC.sub_mem hβ (JC.mul_mem_left _ he')
    have h2 : β * v ∈ J := by
      have := hlamJ _ h1
      rwa [hlamG] at this
    have : β = (β * v) * g.eval a₀ - β * (g.eval a₀ * v - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right _ h2) (J.mul_mem_left _ hv)

  let bas := (AdjoinRoot.powerBasis' hf).basis
  have hβ : ∀ j, ∃ β : B, β • e = e * bas j := fun j ↦
    Submodule.mem_span_singleton.mp (hPN ⟨bas j, trivial, rfl⟩)
  choose β hβ using hβ
  let s : D →ₗ[B] B := bas.constr B β
  have hs : ∀ x, s x • e = e * x := by
    have : LinearMap.smulRight s e = μ := bas.ext fun j ↦ by
      simp only [LinearMap.smulRight_apply, s, Module.Basis.constr_basis, hβ, μ,
        LinearMap.mulLeft_apply]
    intro x
    exact congrArg (fun φ : D →ₗ[B] D ↦ φ x) this

  have hK : ∀ β : B, β • e = 0 → β = 0 := by
    have hu : (1 - s e) • e = 0 := by rw [sub_smul, one_smul, hs, he.eq, sub_self]
    have hβu : ∀ β : B, β • e = 0 → β = β * (1 - s e) := by
      intro β h0
      have : β * s e = 0 := by rw [← smul_eq_mul, ← map_smul, h0, map_zero]
      rw [mul_sub, mul_one, this, sub_zero]
    have huJ : 1 - s e ∈ J := hL _ (by rw [← Algebra.smul_def, hu]; exact JC.zero_mem)
    have hu0 : 1 - s e = 0 := by
      refine eq_of_isIdempotentElem_of_mk_eq hJ ?_ IsIdempotentElem.zero ?_
      · exact (hβu _ hu).symm
      · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact huJ
    intro β h0
    rw [hβu β h0, hu0, mul_zero]

  have hTb : e * (T - ι b) = 0 := by
    rw [mul_sub, ← hb, Algebra.smul_def, mul_comm]; exact sub_self _
  have hfb : (f.eval b) • e = 0 := by
    obtain ⟨r, hr⟩ := sub_dvd_eval_sub T (ι b) (f.map ι)
    rw [eval_map_algebraMap, eval_map_algebraMap, show aeval T f = 0 from hfT,
      aeval_algebraMap_apply_eq_algebraMap_eval, zero_sub] at hr
    rw [Algebra.smul_def]
    have : e * (ι (f.eval b)) = - (e * (T - ι b)) * r := by
      change e * algebraMap B D (f.eval b) = _
      rw [neg_mul, mul_assoc, ← hr]; ring
    rw [mul_comm, this, hTb, neg_zero, zero_mul]
  refine ⟨b, hK _ hfb, hL _ ?_⟩
  have : ι (b - a₀) * e = e * (T - ι a₀) := by
    rw [map_sub, sub_mul, ← Algebra.smul_def, hb]; ring
  rw [this]; exact hwJ

private theorem henselianRing_of_finite : HenselianRing B ((maximalIdeal A).map (algebraMap A B)) where
  jac := map_maximalIdeal_le_jacobson
  is_henselian f hf a₀ h₁ h₂ := exists_root_of_finite f hf a₀ h₁ h₂

private lemma jacobson_bot_ne_top {R : Type u} [portInst62 : CommRing R] [portInst63 : Nontrivial R] :
    Ideal.jacobson (⊥ : Ideal R) ≠ ⊤ := by
  intro h
  have := (Ideal.mem_jacobson_bot.mp (h ▸ Submodule.mem_top : (1 : R) ∈ Ideal.jacobson ⊥)) (-1)
  rw [one_mul, neg_add_cancel] at this
  exact not_isUnit_zero this

private lemma isLocalRing_quotient_factor {R : Type u} [portInst64 : CommRing R] {ε : R}
    (hmax : ∀ M₁ M₂ : Ideal R, M₁.IsMaximal → M₂.IsMaximal → ε ∉ M₁ → ε ∉ M₂ → M₁ = M₂)
    [portInst65 : Nontrivial (R ⧸ Ideal.span {1 - ε})] : IsLocalRing (R ⧸ Ideal.span {1 - ε}) := by
  let q := Ideal.Quotient.mk (Ideal.span {1 - ε})
  have hnot : ∀ M : Ideal (R ⧸ Ideal.span {1 - ε}), M.IsMaximal → ε ∉ M.comap q := by
    intro M hM hε
    have h1 : q (1 - ε) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have : q 1 ∈ M := by
      have := M.add_mem (show q (1 - ε) ∈ M from h1 ▸ M.zero_mem) hε
      rwa [← map_add, sub_add_cancel] at this
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by rwa [map_one] at this))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (R ⧸ Ideal.span {1 - ε})
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' ↦ ?_⟩
  refine Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    (hmax _ _ (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (hnot M' hM') (hnot M hM))

private theorem exists_lift_of_finite {B' : Type u} [portInst66 : CommRing B'] [portInst67 : Algebra B B'] [portInst68 : Algebra.Etale B B']
    (σ : B' →ₐ[B] B ⧸ (maximalIdeal A).map (algebraMap A B)) :
    ∃ τ : B' →ₐ[B] B, (Ideal.Quotient.mkₐ B _).comp τ = σ := by
  classical
  let J : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hJdef : J = (maximalIdeal A).map (algebraMap A B) := rfl
  obtain ⟨n, ε, hε, hmax⟩ := exists_completeOrthogonalIdempotents_finite (A := A) B
  let K : Fin n → Ideal B := fun i ↦ Ideal.span {1 - ε i}
  let iso : B ≃ₐ[B] ∀ i, B ⧸ K i :=
    { __ := AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ B (K i)
      __ := Equiv.ofBijective _ hε.bijective_pi }
  let J' : ∀ i, Ideal (B ⧸ K i) := fun i ↦ (maximalIdeal A).map (algebraMap A (B ⧸ K i))
  have hJJ' : ∀ i, J ≤ (J' i).comap (Ideal.Quotient.mkₐ B (K i)) := by
    intro i
    rw [hJdef, Ideal.map_le_iff_le_comap]
    intro m hm
    exact Ideal.mem_map_of_mem (algebraMap A (B ⧸ K i)) hm
  let ι : ∀ i, (B ⧸ J) →ₐ[B] (B ⧸ K i) ⧸ J' i := fun i ↦
    Ideal.quotientMapₐ (J' i) (Ideal.Quotient.mkₐ B (K i)) (hJJ' i)

  have hι : ∀ i x, ι i x = 0 → Ideal.Quotient.mk J (ε i) * x = 0 := by
    intro i x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : Ideal.Quotient.mk (K i) y ∈ J' i := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hx
    have hJ'map : J' i = J.map (Ideal.Quotient.mk (K i)) := by
      simp only [J', hJdef, Ideal.map_map]
      rfl
    rw [hJ'map, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hy
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hk
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have : ε i * (j + c * (1 - ε i)) = ε i * j := by
      have h2 : ε i * ε i = ε i := hε.idem i
      linear_combination (-c) * h2
    rw [this]; exact J.mul_mem_left _ hj

  have hlift : ∀ i, ∃ τi : B' →ₐ[B] B ⧸ K i, ∀ x,
      Ideal.Quotient.mk (J' i) (τi x) = ι i (σ x) := by
    intro i
    letI portLocal69 : Module.Finite A (B ⧸ K i) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ A _).toLinearMap
        Ideal.Quotient.mk_surjective
    letI hH : HenselianRing (B ⧸ K i) (J' i) := henselianRing_of_finite
    rcases subsingleton_or_nontrivial (B ⧸ K i) with hs | hs
    · refine ⟨⟨⟨⟨⟨fun _ ↦ 0, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩,
        Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩,
        fun x ↦ ?_⟩
      letI portLocal70 : Subsingleton ((B ⧸ K i) ⧸ J' i) := Ideal.Quotient.subsingleton_iff.mpr
        (Subsingleton.elim _ _)
      exact Subsingleton.elim _ _
    · letI portFactorLocal : IsLocalRing (B ⧸ K i) := isLocalRing_quotient_factor (hmax i)
      letI portLocal71 : Nontrivial ((B ⧸ K i) ⧸ J' i) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h ↦ jacobson_bot_ne_top (top_le_iff.mp (h ▸ hH.jac)))
      letI portLocal72 : IsLocalRing ((B ⧸ K i) ⧸ J' i) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      let σi : (B ⧸ K i) ⊗[B] B' →ₐ[B ⧸ K i] (B ⧸ K i) ⧸ J' i :=
        Algebra.TensorProduct.lift (Algebra.ofId _ _) ((ι i).comp σ)
          (fun _ _ ↦ Commute.all _ _)
      obtain ⟨t, ht⟩ := exists_lift_of_isLocalRing σi
      refine ⟨(t.restrictScalars B).comp Algebra.TensorProduct.includeRight, fun x ↦ ?_⟩
      have := congrArg (fun φ : (B ⧸ K i) ⊗[B] B' →ₐ[B ⧸ K i] _ ↦ φ (1 ⊗ₜ x)) ht
      simpa [σi] using this
  choose τi hτi using hlift
  let τ : B' →ₐ[B] B := iso.symm.toAlgHom.comp (AlgHom.pi τi)
  refine ⟨τ, AlgHom.ext fun x ↦ ?_⟩
  have hτ : ∀ i, Ideal.Quotient.mk (K i) (τ x) = τi i x := fun i ↦
    congrFun (iso.apply_symm_apply (fun i ↦ τi i x)) i
  have hd : ∀ i, Ideal.Quotient.mk J (ε i) * (Ideal.Quotient.mk J (τ x) - σ x) = 0 := by
    intro i
    refine hι i _ ?_
    rw [map_sub, sub_eq_zero]
    change Ideal.Quotient.mk (J' i) (Ideal.Quotient.mk (K i) (τ x)) = _
    rw [hτ, hτi]
  have h0 : Ideal.Quotient.mk J (τ x) - σ x = 0 := by
    have : Ideal.Quotient.mk J (τ x) - σ x =
        ∑ i, Ideal.Quotient.mk J (ε i) * (Ideal.Quotient.mk J (τ x) - σ x) := by
      rw [← Finset.sum_mul, ← map_sum, hε.complete, map_one, one_mul]
    rw [this, Finset.sum_eq_zero fun i _ ↦ hd i]
  exact sub_eq_zero.mp h0

private theorem existsUnique_lift_of_finite {B' : Type u} [portInst73 : CommRing B'] [portInst74 : Algebra B B']
    [portInst75 : Algebra.Etale B B'] (σ : B' →ₐ[B] B ⧸ (maximalIdeal A).map (algebraMap A B)) :
    ∃! τ : B' →ₐ[B] B, (Ideal.Quotient.mkₐ B _).comp τ = σ := by
  obtain ⟨τ, hτ⟩ := exists_lift_of_finite σ
  exact ⟨τ, hτ, fun τ' hτ' ↦
    eq_of_comp_mk_eq map_maximalIdeal_le_jacobson (hτ'.trans hτ.symm)⟩

end Finite

section Morphisms
variable {A : Type u} [portRingA : CommRing A] [portHenselA : HenselianLocalRing A]
  {B : Type u} [portRingB : CommRing B] [portAlgebraAB : Algebra A B]
  [portEtaleAB : Algebra.Etale A B]
  {D : Type u} [portRingD : CommRing D] [portAlgebraAD : Algebra A D]
  [portFiniteAD : Module.Finite A D]

private def finiteSectionEquiv :
    (D ⊗[A] B →ₐ[D] D) ≃
      (D ⊗[A] B →ₐ[D] D ⧸ (maximalIdeal A).map (algebraMap A D)) :=
  Equiv.ofBijective (fun f => (Ideal.Quotient.mkₐ D _).comp f) (by
    constructor
    · intro f g h
      exact eq_of_comp_mk_eq (map_maximalIdeal_le_jacobson (A := A)) h
    · intro σ
      obtain ⟨τ, hτ, hUnique⟩ := existsUnique_lift_of_finite (A := A) σ
      exact ⟨τ, hτ⟩)

private def homEquivQuotTarget :
    (B →ₐ[A] D) ≃ (B →ₐ[A] D ⧸ (maximalIdeal A).map (algebraMap A D)) :=
  (AlgHom.liftEquiv A D B D).trans
    ((finiteSectionEquiv (A := A) (B := B) (D := D)).trans
      (AlgHom.liftEquiv A D B (D ⧸ (maximalIdeal A).map (algebraMap A D))).symm)

private lemma homEquivQuotTarget_apply (φ : B →ₐ[A] D) (b : B) :
    homEquivQuotTarget (A := A) φ b = Ideal.Quotient.mk _ (φ b) := by
  simp only [homEquivQuotTarget, finiteSectionEquiv, Equiv.trans_apply,
    AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply]
  show (Ideal.Quotient.mkₐ D ((maximalIdeal A).map (algebraMap A D)))
      ((AlgHom.liftEquiv A D B D φ) (1 ⊗ₜ[A] b)) = _
  rw [AlgHom.liftEquiv_tmul, one_smul, Ideal.Quotient.mkₐ_eq_mk]

private def homEquivTensor :
    (B →ₐ[A] D) ≃ ((A ⧸ maximalIdeal A) ⊗[A] B →ₐ[A ⧸ maximalIdeal A]
      (A ⧸ maximalIdeal A) ⊗[A] D) :=
  (homEquivQuotTarget (A := A)).trans
    ((AlgHom.liftEquiv A (A ⧸ maximalIdeal A) B
        (D ⧸ (maximalIdeal A).map (algebraMap A D))).trans
      (AlgEquiv.arrowCongr AlgEquiv.refl
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D (maximalIdeal A))))

private lemma homEquivTensor_apply (φ : B →ₐ[A] D) :
    homEquivTensor (A := A) φ =
      Algebra.TensorProduct.map (AlgHom.id (A ⧸ maximalIdeal A) (A ⧸ maximalIdeal A)) φ := by
  apply Algebra.TensorProduct.ext_ring
  ext b
  simp [homEquivTensor, AlgEquiv.arrowCongr, homEquivQuotTarget_apply]

end Morphisms
end HenselianResidueLifting

private noncomputable def henselian_residue_baseChange_fullyFaithful
    (R : Type u) [hR : CommRing R] [hLocal : HenselianLocalRing R] :
    (CommAlgCat.FiniteEtale.baseChange.{u, u} R (IsLocalRing.ResidueField R)).FullyFaithful := by
  classical
  refine
    { preimage := fun {X Y} f => CommAlgCat.FiniteEtale.ofHom
        ((HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm f.hom.hom)
      map_preimage := ?_
      preimage_map := ?_ }
  · intro X Y f
    ext x
    change Algebra.TensorProduct.map
        (AlgHom.id (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R))
        ((HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm
          f.hom.hom) x = f.hom.hom x
    exact (DFunLike.congr_fun (HenselianResidueLifting.homEquivTensor_apply (A := R) (B := X)
        (D := Y) ((HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm
          f.hom.hom)) x).symm.trans
      (DFunLike.congr_fun ((HenselianResidueLifting.homEquivTensor (A := R) (B := X)
        (D := Y)).apply_symm_apply f.hom.hom) x)
  · intro X Y f
    have h : (HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm
        (Algebra.TensorProduct.map
          (AlgHom.id (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)) f.hom.hom) =
        f.hom.hom := by
      exact (congrArg (HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm
        (HenselianResidueLifting.homEquivTensor_apply (A := R) (B := X) (D := Y)
          f.hom.hom).symm).trans
        ((HenselianResidueLifting.homEquivTensor (A := R) (B := X) (D := Y)).symm_apply_apply _)
    ext x
    exact DFunLike.congr_fun h x

/-- Finite étale algebras over a strictly henselian local ring are split -/
theorem _root_.solution
    (R S : Type u) [hR : CommRing R] [hS : CommRing S]
    [hLocal : HenselianLocalRing R] [hSep : IsSepClosed (IsLocalRing.ResidueField R)]
    [hAlg : Algebra R S] [hFinite : Module.Finite R S] [hEtale : Algebra.Etale R S] :
    ∃ n : ℕ, Nonempty (S ≃ₐ[R] (Fin n → R)) := by
  classical
  let K := IsLocalRing.ResidueField R
  let T := K ⊗[R] S
  letI instFiniteT : Module.Finite K T := inferInstance
  letI instEtaleT : Algebra.Etale K T := inferInstance
  letI instArtinianT : IsArtinianRing T := isArtinian_of_tower K inferInstance
  letI instFiniteSpectrum : Finite (PrimeSpectrum T) := inferInstance
  letI instFintypeSpectrum : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
  let n := Fintype.card (PrimeSpectrum T)
  let eFiber : T ≃ₐ[K] (Fin n → K) :=
    (Algebra.FormallyEtale.equivPiOfIsSepClosed K T).trans
      (AlgEquiv.piCongrLeft' K (fun _ : PrimeSpectrum T => K)
        (Fintype.equivFin (PrimeSpectrum T)))
  let eProduct : K ⊗[R] (Fin n → R) ≃ₐ[K] (Fin n → K) :=
    Algebra.TensorProduct.piScalarRight R K K (Fin n)
  let F := CommAlgCat.FiniteEtale.baseChange.{u, u} R K
  let A := CommAlgCat.FiniteEtale.of R S
  let B := CommAlgCat.FiniteEtale.of R (Fin n → R)
  let eBase : F.obj A ≅ F.obj B :=
    CommAlgCat.FiniteEtale.isoMk (eFiber.trans eProduct.symm)
  let eLift : A ≅ B := (henselian_residue_baseChange_fullyFaithful R).preimageIso eBase
  let eAlg : S ≃ₐ[R] (Fin n → R) :=
    CommAlgCat.algEquivOfIso ((ObjectProperty.ι (CommAlgCat.finiteEtale R)).mapIso eLift)
  exact ⟨n, ⟨eAlg⟩⟩

end Algebra
end

end
