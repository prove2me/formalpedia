-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_point_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:38:22.951441+00:00
-- url     : https://prove2.me/submissions/f1b775cd-9b32-46d8-b312-0a69abec3240

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Theorems.hex_1a.hex_02.Thm_WeilConjectures_Etale_etale_tensorMap
import Theorems.hex_c4.hex_c4.Thm_WeilConjectures_Etale_exists_etale_point_split_aux
import Theorems.hex_b0.hex_0e.Thm_WeilConjectures_Etale_exists_etale_radField_family
import Theorems.hex_0b.hex_5f.Thm_WeilConjectures_Etale_mem_radField_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_point_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RadField

variable {R : Type*} [CommRing R] {Ω : Type v} [Field Ω]

lemma mem_radField_of_mem_closure (φ : R →+* Ω) {x : Ω}
    (hx : x ∈ Subfield.closure (Set.range φ)) : x ∈ radField φ :=
  (mem_radField_iff φ x).2 ⟨0, by simpa using hx⟩

lemma apply_mem_radField (φ : R →+* Ω) (r : R) : φ r ∈ radField φ :=
  mem_radField_of_mem_closure φ (Subfield.subset_closure ⟨r, rfl⟩)

end RadField

end WeilConjectures.Etale

end

section

open TensorProduct

namespace WeilConjectures.Etale

universe u v

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {Ω : Type v} [Field Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in

/-- Splitting a finite algebra étale locally along geometric points -/
theorem _root_.solution {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    {ι : Type u} (β : ι → B →ₐ[A] Ω) (hβ : Function.Bijective β)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)]
    [∀ i, Algebra A (C i)] [∀ i, IsScalarTower A B (C i)] [∀ i, Algebra.Etale B (C i)]
    (γ : ∀ i, C i →ₐ[A] Ω) (hγ : ∀ i b, γ i (algebraMap B (C i) b) = β i b) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (e : ι → A' ⊗[A] B)
      (σ : ∀ i, C i →+* Localization.Away (e i)),
      (∀ i, (σ i).comp (algebraMap B (C i)) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      Ideal.span (Set.range e) = ⊤ ∧
      (∀ i (μ : B →ₐ[A] Ω), evPt φ μ (e i) ≠ 0 → μ = β i) ∧
      (∀ i, ∃ ε : Localization.Away (e i) →+* Ω,
        ε.comp (algebraMap _ _) = (evPt φ (β i)).toRingHom ∧ ε.comp (σ i) = (γ i).toRingHom) := by
  have : Finite ι := Finite.of_injective β hβ.1
  have : ∀ i, Algebra.FiniteType A (C i) := fun i ↦
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : ∀ i, Algebra.QuasiFinite A (C i) := fun i ↦ Algebra.QuasiFinite.trans A B (C i)

  obtain ⟨A₁, _, _, _, φ₁, hrad₁⟩ := exists_etale_radField_family C γ
  let _ : Algebra A₁ Ω := φ₁.toRingHom.toAlgebra
  have : IsScalarTower A A₁ Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (φ₁.commutes a).symm)

  let B₁ := A₁ ⊗[A] B
  let L₁ : (B →ₐ[A] Ω) → B₁ →ₐ[A₁] Ω := fun μ ↦
    Algebra.TensorProduct.lift (Algebra.ofId A₁ Ω) μ (fun _ _ ↦ .all _ _)
  have hL₁ : ∀ μ (a : A₁) (b : B), L₁ μ (a ⊗ₜ b) = φ₁ a * μ b := fun μ a b ↦ by
    simp [L₁]
    rfl
  let β₁ : ι → B₁ →ₐ[A₁] Ω := fun i ↦ L₁ (β i)
  have hβ₁ : ∀ i (a : A₁) (b : B), β₁ i (a ⊗ₜ b) = φ₁ a * β i b := fun i a b ↦ hL₁ _ a b
  have hβ₁surj : ∀ μ : B₁ →ₐ[A₁] Ω, ∃ i, β₁ i = μ := by
    intro μ
    obtain ⟨i, hi⟩ := hβ.2 ((μ.restrictScalars A).comp Algebra.TensorProduct.includeRight)
    refine ⟨i, ?_⟩
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [hβ₁, hi]
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply]
    rw [show a ⊗ₜ[A] b = a • ((1 : A₁) ⊗ₜ[A] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Algebra.smul_def]
    rfl
  have hβ₁inj : Function.Injective β₁ := by
    intro i i' h
    apply hβ.1
    ext b
    have := congrArg (fun μ : B₁ →ₐ[A₁] Ω ↦ μ ((1 : A₁) ⊗ₜ b)) h
    simpa [hβ₁] using this
  let C₁ : ι → Type u := fun β ↦ A₁ ⊗[A] C β
  let instB : ∀ β, Algebra B₁ (C₁ β) := fun β ↦ (tensorMap A B (C β) A₁).toRingHom.toAlgebra
  have instE : ∀ β, Algebra.Etale B₁ (C₁ β) := fun β ↦ etale_tensorMap A B (C β) A₁
  have instT : ∀ β, IsScalarTower A₁ B₁ (C₁ β) := fun β ↦ IsScalarTower.of_algebraMap_eq
    (fun x ↦ by
      change x ⊗ₜ[A] (1 : C β) = (tensorMap A B (C β) A₁) (x ⊗ₜ 1)
      simp)
  let γ₁ : ∀ β, C₁ β →ₐ[A₁] Ω := fun β ↦
    Algebra.TensorProduct.lift (Algebra.ofId A₁ Ω) (γ β) (fun _ _ ↦ .all _ _)
  have hγ₁t : ∀ β (a : A₁) (c : C β), γ₁ β (a ⊗ₜ c) = φ₁ a * γ β c := fun β a c ↦ by
    simp [γ₁]
    rfl
  have hγ₁ : ∀ β x, γ₁ β (algebraMap B₁ (C₁ β) x) = β₁ β x := by
    intro β x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      change γ₁ β ((tensorMap A B (C β) A₁) (a ⊗ₜ b)) = _
      rw [tensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IsScalarTower.coe_toAlgHom', hγ₁t, hγ, hβ₁]
  have hrad : ∀ β c, γ₁ β c ∈ radField (algebraMap A₁ Ω) := by
    intro β c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a c =>
      rw [hγ₁t]
      exact mul_mem (apply_mem_radField _ a) (hrad₁ β c)

  obtain ⟨A', _, _, _, φ', e', σ', hσ', horth, hspan, hiso, hε'⟩ :=
    exists_etale_point_split_aux (A := A₁) (B := B₁) β₁ hβ₁surj hβ₁inj C₁ γ₁ hγ₁ hrad

  let _ : Algebra A A' := ((algebraMap A₁ A').comp (algebraMap A A₁)).toAlgebra
  have : IsScalarTower A A₁ A' := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.Etale A A' := Algebra.Etale.comp A A₁ A'
  let φ : A' →ₐ[A] Ω := φ'.restrictScalars A
  let E : A' ⊗[A₁] B₁ ≃ₐ[A'] A' ⊗[A] B := Algebra.TensorProduct.cancelBaseChange A A₁ A' A' B
  have hE : ∀ (x : A') (a : A₁) (b : B), E (x ⊗ₜ (a ⊗ₜ b)) = (a • x) ⊗ₜ b := fun x a b ↦
    Algebra.TensorProduct.cancelBaseChange_tmul A A₁ A' A' B x a b
  have hev : ∀ μ y, evPt φ μ (E y) = evPt φ' (L₁ μ) y := by
    intro μ y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => rw [tmul_add, map_add, map_add, map_add, hz, hw]
      | tmul a b =>
        rw [hE, evPt_tmul, evPt_tmul, hL₁, Algebra.smul_def, map_mul]
        change φ' (algebraMap A₁ A' a) * φ' x * μ b = φ' x * (φ₁ a * μ b)
        rw [φ'.commutes]
        change φ₁ a * φ' x * μ b = _
        ring
  let e : ι → A' ⊗[A] B := fun β ↦ E (e' β)
  let iC : ∀ β, C β →+* C₁ β := fun β ↦
    (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := C β)).toRingHom
  let σ : ∀ β, C β →+* Localization.Away (e β) := fun β ↦
    (Localization.awayMap E.toRingHom (e' β)).comp ((σ' β).comp (iC β))
  refine ⟨A', inferInstance, inferInstance, inferInstance, φ, e, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine RingHom.ext fun b ↦ ?_
    have h1 : iC i (algebraMap B (C i) b) = algebraMap B₁ (C₁ i) ((1 : A₁) ⊗ₜ b) := by
      change (1 : A₁) ⊗ₜ[A] algebraMap B (C i) b = (tensorMap A B (C i) A₁) (1 ⊗ₜ b)
      simp
    have h2 := RingHom.congr_fun (hσ' i) ((1 : A₁) ⊗ₜ b)
    simp only [RingHom.comp_apply] at h2
    change Localization.awayMap E.toRingHom (e' i) (σ' i (iC i (algebraMap B _ b))) = _
    rw [h1, h2, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    change algebraMap (A' ⊗[A] B) _ (E ((1 : A') ⊗ₜ ((1 : A₁) ⊗ₜ b))) = _
    rw [hE, one_smul]
    rfl
  · intro i i' hne
    change E (e' i) * E (e' i') = 0
    rw [← map_mul, horth i i' hne, map_zero]
  · have := congrArg (Ideal.map E.toRingHom) hspan
    rw [Ideal.map_span, ← Set.range_comp, Ideal.map_top] at this
    exact this
  · intro i μ hμ
    change evPt φ μ (E (e' i)) ≠ 0 at hμ
    rw [hev] at hμ
    have h1 := hiso i (L₁ μ) hμ
    ext b
    have := congrArg (fun ν : B₁ →ₐ[A₁] Ω ↦ ν ((1 : A₁) ⊗ₜ b)) h1
    simpa [hL₁, hβ₁] using this
  · intro i
    obtain ⟨ε', hε'a, hε'σ⟩ := hε' i
    have hne : evPt φ (β i) (e i) ≠ 0 := by
      change evPt φ (β i) (E (e' i)) ≠ 0
      have h3 := RingHom.congr_fun hε'a (e' i)
      simp only [RingHom.comp_apply] at h3
      rw [hev]
      change (evPt φ' (β₁ i)).toRingHom (e' i) ≠ 0
      rw [← h3]
      exact (IsLocalization.Away.algebraMap_isUnit (e' i)).map ε' |>.ne_zero
    have hu : IsUnit ((evPt φ (β i)).toRingHom (e i)) := Ne.isUnit hne
    let ε : Localization.Away (e i) →+* Ω := IsLocalization.Away.lift (e i) hu
    have hε : ∀ y, ε (algebraMap _ _ y) = evPt φ (β i) y := fun y ↦
      IsLocalization.Away.lift_eq (e i) hu y
    refine ⟨ε, RingHom.ext hε, RingHom.ext fun c ↦ ?_⟩
    have hεε' : ε.comp (Localization.awayMap E.toRingHom (e' i)) = ε' := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (e' i)) (RingHom.ext fun y ↦ ?_)
      change ε (Localization.awayMap E.toRingHom (e' i) (algebraMap _ _ y)) = ε' (algebraMap _ _ y)
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      change ε (algebraMap _ _ (E y)) = _
      have h3 := RingHom.congr_fun hε'a y
      simp only [RingHom.comp_apply] at h3
      rw [hε, hev, h3]
      rfl
    have h3 := RingHom.congr_fun hεε' (σ' i (iC i c))
    have h4 := RingHom.congr_fun hε'σ (iC i c)
    simp only [RingHom.comp_apply] at h3 h4
    refine h3.trans (h4.trans ?_)
    change γ₁ i ((1 : A₁) ⊗ₜ c) = γ i c
    rw [hγ₁t, map_one, one_mul]

end Split

end WeilConjectures.Etale

end
