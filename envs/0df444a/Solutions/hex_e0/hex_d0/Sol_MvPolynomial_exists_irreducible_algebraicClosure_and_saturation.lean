-- Prove2me | solution 1 for MvPolynomial.exists_irreducible_algebraicClosure_and_saturation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:58.992421+00:00
-- url     : https://prove2.me/submissions/a88835e5-a17f-4378-8e1f-ae6ba6e2e09e

import Mathlib
import Theorems.hex_6b.hex_8c.Thm_Polynomial_exists_irreducible_ker_eq_span_of_algebraicIndependent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `MvPolynomial.exists_irreducible_algebraicClosure_and_saturation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial in

private lemma q16oif_clear {A : Type} [CommRing A] [IsDomain A] (σ : Type)
    (h : MvPolynomial σ (FractionRing A)) :
    ∃ (h' : MvPolynomial σ A) (b : A), b ≠ 0 ∧
      h * MvPolynomial.C (algebraMap A (FractionRing A) b) = MvPolynomial.map (algebraMap A _) h' := by
  obtain ⟨⟨h', ⟨_, ⟨b, hb, rfl⟩⟩⟩, hh⟩ :=
    IsLocalization.surj ((nonZeroDivisors A).map (MvPolynomial.C (σ := σ))) h
  refine ⟨h', b, nonZeroDivisors.ne_zero hb, ?_⟩
  simpa [MvPolynomial.map_C] using hh

/-- An absolutely irreducible defining polynomial with bounded saturation -/
theorem _root_.solution
    {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field L] [Algebra A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    {d : ℕ} (tL : Fin d → L) (ht : AlgebraicIndependent (FractionRing A) tL) (α : L)
    (hα : ∃ Q : Polynomial (MvPolynomial (Fin d) (FractionRing A)), Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.aeval tL).toRingHom α = 0)
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[FractionRing A] L)) :
    ∃ (P : MvPolynomial (Fin (d + 1)) A) (a : A), a ≠ 0 ∧
      Irreducible (MvPolynomial.map (algebraMap A (AlgebraicClosure (FractionRing A))) P) ∧
      MvPolynomial.aeval (Fin.cons α tL) P = 0 ∧
      ∀ Q : MvPolynomial (Fin (d + 1)) A, MvPolynomial.aeval (Fin.cons α tL) Q = 0 →
        MvPolynomial.C a * Q ∈ Ideal.span {P} := by
  classical
  obtain ⟨P₀, hP₀irr, -, hker⟩ := Polynomial.exists_irreducible_ker_eq_span_of_algebraicIndependent tL ht α hα
  let e := MvPolynomial.finSuccEquiv (FractionRing A) d
  let ev := MvPolynomial.aeval (R := FractionRing A) (Fin.cons α tL : Fin (d + 1) → L)
  have hcomp : (ev : MvPolynomial (Fin (d + 1)) (FractionRing A) →+* L) =
      (Polynomial.eval₂RingHom (MvPolynomial.aeval tL).toRingHom α).comp e.toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ev, e, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, e, MvPolynomial.finSuccEquiv_X_zero]
      · simp [ev, e, MvPolynomial.finSuccEquiv_X_succ]
  have hevg : ∀ f, ev f = Polynomial.eval₂RingHom (MvPolynomial.aeval tL).toRingHom α (e f) :=
    fun f => congrArg (fun φ : MvPolynomial (Fin (d + 1)) (FractionRing A) →+* L => φ f) hcomp
  let PK := e.symm P₀
  have hkerK : ∀ f, ev f = 0 ↔ PK ∣ f := by
    intro f
    rw [hevg, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton, ← map_dvd_iff e]
    simp [PK]

  obtain ⟨P, a₀, ha₀, hP⟩ := q16oif_clear (Fin (d + 1)) PK
  have hmapinj : Function.Injective (MvPolynomial.map (σ := Fin (d + 1))
      (algebraMap A (FractionRing A))) := MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  have haevA : ∀ Q : MvPolynomial (Fin (d + 1)) A,
      MvPolynomial.aeval (Fin.cons α tL) Q = ev (MvPolynomial.map (algebraMap A _) Q) := by
    intro Q
    rw [MvPolynomial.aeval_map_algebraMap]
  have hPev : MvPolynomial.aeval (Fin.cons α tL) P = 0 := by
    rw [haevA, ← hP, map_mul, (hkerK PK).mpr dvd_rfl, zero_mul]

  have key : ∀ g : MvPolynomial (Fin (d + 1)) A, MvPolynomial.aeval (Fin.cons α tL) g = 0 →
      ∃ b : A, b ≠ 0 ∧ MvPolynomial.C b * g ∈ Ideal.span {P} := by
    intro g hg
    obtain ⟨h, hh⟩ := (hkerK _).mp ((haevA g).symm.trans hg)
    obtain ⟨h', b, hb, hh'⟩ := q16oif_clear (Fin (d + 1)) h
    refine ⟨a₀ * b, mul_ne_zero ha₀ hb, Ideal.mem_span_singleton.mpr ⟨h', hmapinj ?_⟩⟩
    simp only [map_mul, MvPolynomial.map_C]
    rw [hh, ← hP, ← hh']
    ring
  let I := RingHom.ker (MvPolynomial.aeval (R := A) (Fin.cons α tL : Fin (d + 1) → L))
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsI : ∀ g ∈ s, MvPolynomial.aeval (Fin.cons α tL) g = 0 := fun g hg =>
    (hs ▸ Ideal.subset_span hg : g ∈ I)
  have hfin : ∀ s' : Finset (MvPolynomial (Fin (d + 1)) A), (∀ g ∈ s', MvPolynomial.aeval (Fin.cons α tL) g = 0) →
      ∃ a : A, a ≠ 0 ∧ ∀ g ∈ s', MvPolynomial.C a * g ∈ Ideal.span {P} := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_ne_zero, fun g hg => absurd hg (Finset.notMem_empty g)⟩
    | insert g s' hg ih =>
      intro hall
      obtain ⟨a, ha, hsa⟩ := ih fun g' hg' => hall g' (Finset.mem_insert_of_mem hg')
      obtain ⟨b, hb, hgb⟩ := key g (hall g (Finset.mem_insert_self g s'))
      refine ⟨a * b, mul_ne_zero ha hb, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.mp hg' with rfl | hg'
      · rw [map_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ hgb
      · rw [map_mul, mul_comm (MvPolynomial.C a), mul_assoc]
        exact Ideal.mul_mem_left _ _ (hsa g' hg')
  obtain ⟨a₁, ha₁, hsat⟩ := hfin s hsI
  refine ⟨P, a₁, ha₁, ?_, hPev, ?_⟩
  swap
  · intro Q hQ
    have hQI : Q ∈ Ideal.span (s : Set (MvPolynomial (Fin (d + 1)) A)) := by
      rw [show Ideal.span (s : Set _) = I from hs]
      exact hQ
    refine Submodule.span_induction (p := fun x _ => MvPolynomial.C a₁ * x ∈ Ideal.span {P})
      (fun x hx => hsat x hx) (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact Ideal.add_mem _ hx hy)
      (fun r x _ hx => by
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx) hQI

  have := hdom
  let E := AlgebraicClosure (FractionRing A)
  let Φ : MvPolynomial (Fin (d + 1)) E →ₐ[E] E ⊗[FractionRing A] L :=
    (Algebra.TensorProduct.map (AlgHom.id E E) ev).comp
      (MvPolynomial.algebraTensorAlgEquiv (FractionRing A) E).symm.toAlgHom
  have hagree : ∀ y : E ⊗[FractionRing A] MvPolynomial (Fin (d + 1)) (FractionRing A),
      Algebra.TensorProduct.map (AlgHom.id E E) ev y =
        AlgebraTensorModule.lTensor E E ev.toLinearMap y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c p => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have h1 : ∀ f, Φ f = 0 → MvPolynomial.map (algebraMap _ E) PK ∣ f := by
    intro f hf
    set x := (MvPolynomial.algebraTensorAlgEquiv (FractionRing A) E).symm f with hx
    have hxker : x ∈ LinearMap.ker (AlgebraTensorModule.lTensor E E ev.toLinearMap) := by
      rw [LinearMap.mem_ker, ← hagree]
      exact hf
    rw [Module.Flat.ker_lTensor_eq] at hxker
    obtain ⟨z, hz⟩ := hxker
    have hf' : f = MvPolynomial.algebraTensorAlgEquiv (FractionRing A) E x := by simp [hx]
    rw [hf', ← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c j =>
      obtain ⟨j, hj⟩ := j
      obtain ⟨h, rfl⟩ := (hkerK j).mp hj
      simp only [AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply,
        MvPolynomial.algebraTensorAlgEquiv_tmul, map_mul]
      exact ⟨c • MvPolynomial.map (algebraMap _ E) h, by rw [mul_smul_comm]⟩
    | add y z hy hz =>
      rw [map_add, map_add]
      exact dvd_add hy hz
  have h2 : Φ (MvPolynomial.map (algebraMap _ E) PK) = 0 := by
    have : (MvPolynomial.algebraTensorAlgEquiv (FractionRing A) E).symm
        (MvPolynomial.map (algebraMap _ E) PK) = (1 : E) ⊗ₜ PK := by
      rw [AlgEquiv.symm_apply_eq, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    show Algebra.TensorProduct.map (AlgHom.id E E) ev ((MvPolynomial.algebraTensorAlgEquiv
      (FractionRing A) E).symm (MvPolynomial.map (algebraMap _ E) PK)) = 0
    rw [this, Algebra.TensorProduct.map_tmul, (hkerK PK).mpr dvd_rfl, tmul_zero]
  have hPK0 : PK ≠ 0 := by
    intro h0
    apply hP₀irr.ne_zero
    have : e PK = e 0 := by rw [h0]
    simpa [PK] using this
  have hprime : Prime (MvPolynomial.map (algebraMap (FractionRing A) E) PK) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (MvPolynomial.map_injective _ (algebraMap (FractionRing A) E).injective).ne_iff' (map_zero _)
        |>.mpr hPK0
    · intro hu
      have := hu.map Φ
      rw [h2] at this
      exact not_isUnit_zero this
    · intro f g ⟨k, hk⟩
      have : Φ f * Φ g = 0 := by rw [← map_mul, hk, map_mul, h2, zero_mul]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (h1 f h)
      · exact Or.inr (h1 g h)
  have hmapP : MvPolynomial.map (algebraMap A E) P =
      MvPolynomial.map (algebraMap (FractionRing A) E) PK *
        MvPolynomial.C (algebraMap A E a₀) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) E, ← MvPolynomial.map_map, ← hP, map_mul,
      MvPolynomial.map_C, RingHom.comp_apply]
  rw [hmapP, irreducible_mul_isUnit]
  · exact hprime.irreducible
  · refine (IsUnit.mk0 _ ?_).map MvPolynomial.C
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) E]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr ha₀)

end
