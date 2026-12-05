-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_ratPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:29.350077+00:00
-- url     : https://prove2.me/submissions/52da2059-f85c-407a-b5c8-3fc1b0764f5c

import Mathlib
import Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Theorems.hex_15.hex_dd.Thm_WeilConjectures_Etale_exists_etale_algHom_forall_mem_range
import Theorems.hex_e2.hex_06.Thm_WeilConjectures_Etale_exists_lift_polynomial
import Theorems.hex_03.hex_e2.Thm_WeilConjectures_Etale_exists_separable_forall_splits_nonempty_algHom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_ratPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end RatPt

section Field

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

/-- Rational points after an étale extension over a separably closed point -/
theorem _root_.solution {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (φ : A₁ →ₐ[A] Ω), ∀ (q₁ : Ideal (A₁ ⊗[A] B)) [q₁.IsPrime],
        q₁.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker φ.toRingHom →
        ∃ ψ : C (q₁.comap (algebraMap B (A₁ ⊗[A] B))) →+* q₁.ResidueField,
          ψ.comp (algebraMap B _) = (algebraMap (A₁ ⊗[A] B) q₁.ResidueField).comp
            (algebraMap B (A₁ ⊗[A] B)) := by
  set P := RingHom.ker (algebraMap A Ω)
  have : P.IsPrime := RingHom.ker_isPrime _
  let ι₀ : P.ResidueField →+* Ω := Ideal.ResidueField.lift P (algebraMap A Ω) le_rfl
    (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit hx)
  have hι₀ : ∀ a, ι₀ (algebraMap A _ a) = algebraMap A Ω a := fun a ↦
    Ideal.ResidueField.lift_algebraMap _ _ _ _ a
  have hfin : (P.primesOver B).Finite := Algebra.QuasiFinite.finite_primesOver P

  have key : ∀ T : Finset (Ideal B), (∀ q ∈ T, q ∈ P.primesOver B) →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
        (φ : A₁ →ₐ[A] Ω), ∀ q ∈ T, ∀ (q₁ : Ideal (A₁ ⊗[A] B)) [q₁.IsPrime],
          q₁.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker φ.toRingHom →
          q₁.comap (algebraMap B (A₁ ⊗[A] B)) = q →
          ∃ ψ : C q →+* q₁.ResidueField,
            ψ.comp (algebraMap B _) = (algebraMap (A₁ ⊗[A] B) q₁.ResidueField).comp
              (algebraMap B (A₁ ⊗[A] B)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨A, inferInstance, inferInstance, inferInstance,
        Algebra.ofId A Ω, by simp⟩
    | insert q T hqT ih =>
      intro hT
      obtain ⟨A₁, _, _, _, φ₁, h₁⟩ := ih (fun q' hq' ↦ hT q' (Finset.mem_insert_of_mem hq'))
      have hqP : q ∈ P.primesOver B := hT q (Finset.mem_insert_self q T)
      have : q.IsPrime := hqP.1
      have : q.LiesOver P := hqP.2
      obtain ⟨hQp, hQq⟩ := hQ q ‹_› (Ideal.LiesOver.over (P := q) (p := P)).symm
      have : (Q q).LiesOver q := ⟨hQq.symm⟩
      obtain ⟨h, hs, hemb⟩ := exists_poly_ratPt P q (Q q)
      obtain ⟨F, hlc, hroots⟩ := exists_lift_polynomial P ι₀ hι₀ h hs

      let _ : Algebra A₁ Ω := φ₁.toRingHom.toAlgebra
      have : IsScalarTower A A₁ Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (φ₁.commutes a).symm)
      let l := ((h.map ι₀).roots).toList
      have hl : ∀ γ ∈ l, aeval γ (F.map (algebraMap A A₁)) = 0 ∧
          aeval γ (derivative (F.map (algebraMap A A₁))) ≠ 0 := by
        intro γ hγ
        rw [Multiset.mem_toList, mem_roots', IsRoot.def] at hγ
        rw [aeval_map_algebraMap, derivative_map, aeval_map_algebraMap]
        exact hroots γ hγ.2
      have hlc₁ : algebraMap A₁ Ω (F.map (algebraMap A A₁)).leadingCoeff ≠ 0 := by
        by_cases h0 : algebraMap A A₁ F.leadingCoeff = 0
        · exfalso
          apply hlc
          rw [IsScalarTower.algebraMap_apply A A₁ Ω, h0, map_zero]
        · rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ h0, ← IsScalarTower.algebraMap_apply]
          exact hlc
      obtain ⟨A₂, _, _, _, φ₂', hr⟩ :=
        exists_etale_algHom_forall_mem_range (F.map (algebraMap A A₁)) hlc₁ l hl
      let _ : Algebra A A₂ := ((algebraMap A₁ A₂).comp (algebraMap A A₁)).toAlgebra
      have : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
      have : Algebra.Etale A A₂ := Algebra.Etale.comp A A₁ A₂
      let φ₂ : A₂ →ₐ[A] Ω := φ₂'.restrictScalars A
      have hτ : φ₂.comp (IsScalarTower.toAlgHom A A₁ A₂) = φ₁ := by
        ext x
        change φ₂' (algebraMap A₁ A₂ x) = φ₁ x
        rw [φ₂'.commutes]
        rfl
      refine ⟨A₂, inferInstance, inferInstance, inferInstance, φ₂, fun q' hq' ↦ ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · intro q₂ _ hk hq₂
        have : q₂.LiesOver q' := ⟨hq₂.symm⟩
        refine hemb (A₂ ⊗[A] B) q₂ ?_
        set P₂ := RingHom.ker φ₂.toRingHom
        have : P₂.IsPrime := RingHom.ker_isPrime _
        have hP₂P : P₂.LiesOver P := ⟨by
          ext a
          simp [P₂, P, Ideal.under]⟩
        have : q₂.LiesOver P₂ := ⟨hk.symm⟩
        have : q₂.LiesOver P := Ideal.LiesOver.trans q₂ P₂ P
        let phib : P₂.ResidueField →+* Ω := Ideal.ResidueField.lift P₂ φ₂.toRingHom le_rfl
          (fun x hx ↦ by
            simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
            exact Ne.isUnit hx)
        have hphib : ∀ y : A₂, phib (algebraMap A₂ _ y) = φ₂ y := fun y ↦
          Ideal.ResidueField.lift_algebraMap _ _ _ _ y
        let μ := Ideal.ResidueField.map P P₂ (algebraMap A A₂) (P₂.over_def P)
        have hcomp : phib.comp μ = ι₀ := by
          ext a
          simp only [RingHom.comp_apply, μ, Ideal.ResidueField.map_algebraMap, hphib, hι₀]
          exact φ₂.commutes a
        have hfac : Ideal.ResidueField.map P q₂ (algebraMap A (A₂ ⊗[A] B)) (q₂.over_def P) =
            (Ideal.ResidueField.map P₂ q₂ (algebraMap A₂ (A₂ ⊗[A] B)) (q₂.over_def P₂)).comp μ := by
          ext a
          simp only [RingHom.comp_apply, μ, Ideal.ResidueField.map_algebraMap]
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
            ← IsScalarTower.algebraMap_apply]
        rw [hfac, ← Polynomial.map_map]
        refine Splits.map ?_ _
        refine splits_of_roots_mem_range phib _ ?_ ?_ ?_
        · rw [Polynomial.map_map, hcomp]; exact hs.map
        · rw [Polynomial.map_map, hcomp]; exact IsSepClosed.splits_codomain _ hs
        · intro γ hγ
          rw [Polynomial.map_map, hcomp] at hγ
          obtain ⟨y, hy⟩ := hr γ (Multiset.mem_toList.2 hγ)
          exact ⟨algebraMap A₂ _ y, by rw [hphib]; exact hy⟩
      · exact ratPt_transport (IsScalarTower.toAlgHom A A₁ A₂) φ₁ φ₂ hτ q' (C q') (h₁ q' hq')
  obtain ⟨A₁, _, _, _, φ, hφ⟩ := key hfin.toFinset (fun q hq ↦ hfin.mem_toFinset.1 hq)
  refine ⟨A₁, inferInstance, inferInstance, inferInstance, φ, fun q₁ _ hk ↦ ?_⟩
  have hq : q₁.comap (algebraMap B (A₁ ⊗[A] B)) ∈ P.primesOver B := by
    refine ⟨Ideal.comap_isPrime _ _, ⟨?_⟩⟩
    rw [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A A₁ (A₁ ⊗[A] B), ← Ideal.comap_comap, hk]
    ext a
    simp [P]
  exact hφ _ (hfin.mem_toFinset.2 hq) q₁ hk rfl

end Field

end WeilConjectures.Etale

end
