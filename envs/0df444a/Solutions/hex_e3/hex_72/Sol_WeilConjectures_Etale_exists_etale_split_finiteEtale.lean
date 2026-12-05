-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_split_finiteEtale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:42.643162+00:00
-- url     : https://prove2.me/submissions/11f6e348-3b06-432e-900e-3939141e4e99

import Mathlib
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Theorems.hex_26.hex_4b.Thm_WeilConjectures_Etale_exists_away_of_unique_point
import Theorems.hex_d3.hex_e8.Thm_WeilConjectures_Etale_exists_etale_point_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_split_finiteEtale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale

universe u

section UniquePoint

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] [Module.Finite R T]
  [Algebra.Etale R T] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

end UniquePoint

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Algebra.Etale A B] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in

/-- A finite étale algebra splits after an étale extension of the base -/
theorem _root_.solution :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.Etale A R) (_ : R →ₐ[A] Ω)
      (n : ℕ) (E : Fin n → R ⊗[A] B) (τ : Fin n → (R ⊗[A] B →ₐ[R] R)),
      (∀ i j, i ≠ j → E i * E j = 0) ∧ ∑ i, E i = 1 ∧ (∀ i, IsIdempotentElem (E i)) ∧
      ∀ i z, τ i z = 0 ↔ E i * z = 0 := by
  classical

  obtain ⟨A', _, _, _, φ, e, σ, -, horth, hspan, huniq, hε⟩ :=
    exists_etale_point_split (A := A) (B := B) (Ω := Ω) (ι := B →ₐ[A] Ω) id
      Function.bijective_id (fun _ ↦ B) (fun i ↦ i) (fun _ _ ↦ rfl)
  let ι := B →ₐ[A] Ω
  have : Finite ι := Finite.of_injective _ (Function.injective_id (α := ι))
  let _ : Fintype ι := Fintype.ofFinite ι
  let S := A' ⊗[A] B

  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun (v := e) (x := (1 : S))).1
    (by rw [hspan]; exact Submodule.mem_top)
  let E' : ι → S := fun i ↦ c i * e i
  have he : ∀ i, e i = E' i * e i := by
    intro i
    have h : e i * ∑ j, c j * e j = e i * (c i * e i) := by
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [mul_comm (c j), ← mul_assoc, horth i j (Ne.symm hj), zero_mul]) (by simp)]
    rw [hc, mul_one] at h
    calc e i = e i * (c i * e i) := h
      _ = E' i * e i := by change _ = c i * e i * e i; ring
  have horthE : ∀ i j, i ≠ j → E' i * E' j = 0 := by
    intro i j hij
    change c i * e i * (c j * e j) = 0
    rw [mul_mul_mul_comm, horth i j hij, mul_zero]
  have hsumE : ∑ i, E' i = 1 := hc
  have hidemE : ∀ i, IsIdempotentElem (E' i) := by
    intro i
    change E' i * E' i = E' i
    conv_rhs => rw [show E' i = c i * e i from rfl, he i]
    change c i * e i * (c i * e i) = c i * (c i * e i * e i)
    ring
  have hE'def : ∀ i, E' i = c i * e i := fun _ ↦ rfl
  clear_value E'

  let _ : Algebra A' Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower A A' Ω := IsScalarTower.of_algebraMap_eq (fun x ↦ (φ.commutes x).symm)
  have key : ∀ i : ι, ∃ a : A', φ a ≠ 0 ∧
      (∀ t : Localization.Away (E' i), ∃ c : A', a • t = algebraMap A' _ c) ∧
      (∀ c : A', algebraMap A' (Localization.Away (E' i)) c = 0 → ∃ n : ℕ, a ^ n * c = 0) := by
    intro i
    let T := Localization.Away (E' i)
    have hsurjT : Function.Surjective (algebraMap S T) :=
      IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (E' i) (hidemE i)
    have : Module.Finite S T := Module.Finite.of_surjective (Algebra.linearMap S T) hsurjT
    have : Module.Finite A' T := Module.Finite.trans S T
    have : Algebra.Etale A' T := Algebra.Etale.comp A' S T

    have hne : evPt φ i (e i) ≠ 0 := by
      obtain ⟨ε, hε1, -⟩ := hε i
      intro h0
      have hu : IsUnit (ε (algebraMap S (Localization.Away (e i)) (e i))) :=
        (IsLocalization.Away.algebraMap_isUnit (e i)).map ε
      rw [← RingHom.comp_apply, hε1] at hu
      exact hu.ne_zero h0
    have hneE : evPt φ i (E' i) ≠ 0 := by
      intro h0
      apply hne
      rw [he i, map_mul, h0, zero_mul]
    let μ₀ : T →ₐ[A'] Ω :=
      { IsLocalization.Away.lift (E' i) (Ne.isUnit hneE) with
        commutes' := fun x ↦ by
          change IsLocalization.Away.lift (E' i) (Ne.isUnit hneE)
            (algebraMap S T (algebraMap A' S x)) = φ x
          rw [IsLocalization.Away.lift_eq]
          change evPt φ i (x ⊗ₜ 1) = φ x
          rw [evPt_tmul, map_one, mul_one] }
    have hμ₀ : ∀ s : S, μ₀ (algebraMap S T s) = evPt φ i s := fun s ↦
      IsLocalization.Away.lift_eq (E' i) (Ne.isUnit hneE) s
    have huniqT : ∀ μ : T →ₐ[A'] Ω, μ = μ₀ := by
      intro μ
      let ν : S →ₐ[A] Ω := (μ.restrictScalars A).comp (IsScalarTower.toAlgHom A S T)
      let νB : B →ₐ[A] Ω := ν.comp Algebra.TensorProduct.includeRight
      have hν : evPt φ νB = ν := by
        apply Algebra.TensorProduct.ext'
        intro x b
        rw [evPt_tmul]
        have h1 : x ⊗ₜ[A] b = (x ⊗ₜ[A] (1 : B)) * ((1 : A') ⊗ₜ[A] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h1, map_mul]
        congr 1
        change φ x = μ (algebraMap S T (algebraMap A' S x))
        rw [← IsScalarTower.algebraMap_apply]
        exact (μ.commutes x).symm
      have hνE : ν (E' i) ≠ 0 := by
        change μ (algebraMap S T (E' i)) ≠ 0
        exact ((IsLocalization.Away.algebraMap_isUnit (E' i)).map μ).ne_zero
      have hνe : evPt φ νB (e i) ≠ 0 := by
        rw [hν]
        intro h0
        apply hνE
        rw [hE'def, map_mul, h0, mul_zero]
      have hB : νB = i := huniq i νB hνe
      apply AlgHom.coe_ringHom_injective
      refine IsLocalization.ringHom_ext (Submonoid.powers (E' i)) (RingHom.ext fun s ↦ ?_)
      change μ (algebraMap S T s) = μ₀ (algebraMap S T s)
      rw [hμ₀]
      calc μ (algebraMap S T s) = ν s := rfl
        _ = evPt φ νB s := by rw [hν]
        _ = evPt φ i s := by rw [hB]
    obtain ⟨a, ha, hS, hI⟩ := exists_away_of_unique_point (R := A') (T := T) μ₀ huniqT
    exact ⟨a, ha, hS, hI⟩
  choose a ha hS hI using key

  let a₀ : A' := ∏ i, a i
  have ha₀ : φ a₀ ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 (fun i _ ↦ ha i)
  have hS₀ : ∀ i (t : Localization.Away (E' i)), ∃ c : A', a₀ • t = algebraMap A' _ c := by
    intro i t
    obtain ⟨c', hc'⟩ := hS i t
    refine ⟨(∏ j ∈ Finset.univ.erase i, a j) * c', ?_⟩
    rw [show a₀ = (∏ j ∈ Finset.univ.erase i, a j) * a i from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, mul_smul, hc', Algebra.smul_def,
      map_mul]
  have hI₀ : ∀ i (c : A'), algebraMap A' (Localization.Away (E' i)) c = 0 →
      ∃ n : ℕ, a₀ ^ n * c = 0 := by
    intro i c' hc'
    obtain ⟨n, hn⟩ := hI i c' hc'
    refine ⟨n, ?_⟩
    rw [show a₀ = (∏ j ∈ Finset.univ.erase i, a j) * a i from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, mul_pow, mul_assoc, hn, mul_zero]
  let R := Localization.Away a₀
  have : Algebra.Etale A' R := inferInstance
  have : Algebra.Etale A R := Algebra.Etale.comp A A' R
  let φR : R →ₐ[A] Ω :=
    { IsLocalization.Away.lift a₀ (Ne.isUnit ha₀) with
      commutes' := fun x ↦ by
        change IsLocalization.Away.lift a₀ (Ne.isUnit ha₀) (algebraMap A R x) = _
        rw [IsScalarTower.algebraMap_apply A A' R, IsLocalization.Away.lift_eq]
        exact φ.commutes x }

  let T : ι → Type u := fun i ↦ Localization.Away (E' i)
  let L : ι → Type u := fun i ↦ Localization.Away (algebraMap A' (T i) a₀)
  have hloc : ∀ i, IsLocalization.Away a₀ (L i) := fun i ↦
    isLocalization_away_of_smul a₀ (hS₀ i) (hI₀ i)
  let eqv : ∀ i, R ≃ₐ[A'] L i := fun i ↦
    letI := hloc i; IsLocalization.algEquiv (Submonoid.powers a₀) R (L i)
  let ρ : ∀ i, S →ₐ[A'] R := fun i ↦ (eqv i).symm.toAlgHom.comp
    ((IsScalarTower.toAlgHom A' (T i) (L i)).comp (IsScalarTower.toAlgHom A' S (T i)))
  have hρE : ∀ i, ρ i (E' i) = 1 := by
    intro i
    have h1 : algebraMap S (T i) (E' i) = 1 :=
      (IsIdempotentElem.iff_eq_one_of_isUnit (IsLocalization.Away.algebraMap_isUnit (E' i))).1
        ((hidemE i).map (algebraMap S (T i)))
    change (eqv i).symm (algebraMap (T i) (L i) (algebraMap S (T i) (E' i))) = 1
    rw [h1, map_one, map_one]

  let Ψ : S →ₐ[A] R ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A' R) (AlgHom.id A B)
  let τ' : ∀ i, R ⊗[A] B →ₐ[R] R := fun i ↦ Algebra.TensorProduct.lift (Algebra.ofId R R)
    (((ρ i).restrictScalars A).comp Algebra.TensorProduct.includeRight) (fun _ _ ↦ .all _ _)
  have hτΨ : ∀ i s, τ' i (Ψ s) = ρ i s := by
    intro i
    have : ((τ' i).restrictScalars A).comp Ψ = (ρ i).restrictScalars A := by
      apply Algebra.TensorProduct.ext'
      intro x b
      change τ' i (Ψ (x ⊗ₜ b)) = ρ i (x ⊗ₜ b)
      have h1 : x ⊗ₜ[A] b = algebraMap A' S x * ((1 : A') ⊗ₜ[A] b) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      conv_rhs => rw [h1, map_mul, AlgHom.commutes]
      simp only [Ψ, τ']
      rfl
    exact fun s ↦ congrArg (fun f : S →ₐ[A] R ↦ f s) this
  let u : R ⊗[A] B := algebraMap R (R ⊗[A] B) (algebraMap A' R a₀)
  have hu : Ψ (algebraMap A' S a₀) = u := by
    change Ψ (a₀ ⊗ₜ 1) = (algebraMap A' R a₀) ⊗ₜ 1
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  have hu_unit : IsUnit u := (IsLocalization.Away.algebraMap_isUnit a₀).map _
  have hsurjΨ : ∀ z : R ⊗[A] B, ∃ (s : S) (k : ℕ), u ^ k * z = Ψ s := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul r b =>
      obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers a₀) r
      obtain ⟨k, hk⟩ := y.2
      have hk' : a₀ ^ k = y := hk
      refine ⟨x ⊗ₜ b, k, ?_⟩
      change (algebraMap R (R ⊗[A] B) (algebraMap A' R a₀)) ^ k * _ = _
      rw [← map_pow, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_pow, hk',
        IsLocalization.mk'_spec']
      simp only [Ψ]
      rfl
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨s₁, k₁, hk₁⟩ := h₁
      obtain ⟨s₂, k₂, hk₂⟩ := h₂
      refine ⟨algebraMap A' S a₀ ^ k₂ * s₁ + algebraMap A' S a₀ ^ k₁ * s₂, k₁ + k₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hu, ← hk₁, ← hk₂]
      ring
  have hker : ∀ i z, τ' i z = 0 ↔ Ψ (E' i) * z = 0 := by
    intro i z
    constructor
    · intro hz
      obtain ⟨s, k, hsk⟩ := hsurjΨ z
      have hρs : ρ i s = 0 := by
        rw [← hτΨ, ← hsk, map_mul, hz, mul_zero]
      have h1 : algebraMap (T i) (L i) (algebraMap S (T i) s) = 0 := by
        have : (eqv i).symm (algebraMap (T i) (L i) (algebraMap S (T i) s)) = 0 := hρs
        rwa [map_eq_zero_iff _ (eqv i).symm.injective] at this
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A' (T i) a₀)) (L i) _).1 h1
      change algebraMap A' (T i) a₀ ^ m * algebraMap S (T i) s = 0 at hm
      rw [IsScalarTower.algebraMap_apply A' S (T i), ← map_pow, ← map_mul] at hm
      obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (E' i)) (T i) _).1 hm
      change E' i ^ l * (algebraMap A' S a₀ ^ m * s) = 0 at hl
      have hE : E' i * (algebraMap A' S a₀ ^ m * s) = 0 := by
        rw [← (hidemE i).pow_succ_eq l, pow_succ', mul_assoc, hl, mul_zero]
      have h2 := congrArg Ψ hE
      rw [map_mul Ψ (E' i), map_mul Ψ, map_pow, hu, map_zero, ← hsk] at h2
      have h3 : (u ^ m * u ^ k) * (Ψ (E' i) * z) = 0 := by
        rw [← h2]; ring
      exact ((hu_unit.pow m).mul (hu_unit.pow k)).mul_right_eq_zero.1 h3
    · intro hz
      have : τ' i (Ψ (E' i) * z) = τ' i z := by
        rw [map_mul, hτΨ, hρE, one_mul]
      rw [← this, hz, map_zero]

  let eι := Fintype.equivFin ι
  refine ⟨R, inferInstance, inferInstance, inferInstance, φR, Fintype.card ι,
    fun k ↦ Ψ (E' (eι.symm k)), fun k ↦ τ' (eι.symm k), ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    rw [← map_mul, horthE _ _ (fun h ↦ hkl (eι.symm.injective h)), map_zero]
  · rw [← map_sum, Equiv.sum_comp eι.symm E', hsumE, map_one]
  · intro k
    exact (hidemE _).map Ψ
  · intro k z
    exact hker _ z

end Split

end WeilConjectures.Etale
end

end
