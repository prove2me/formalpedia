-- Prove2me | solution 1 for WeilConjectures.Etale.exists_centered_chain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:36.915396+00:00
-- url     : https://prove2.me/submissions/2832f787-6b5c-4618-86e6-5015946f779c

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_centered_chain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

private theorem chartGood_comp_algEquiv {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] {d : ℕ}
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (τ : MvPolynomial (Fin d) K ≃ₐ[K] MvPolynomial (Fin d) K)
    (hf : ChartGood f) : ChartGood (f.comp τ.toAlgHom) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have e : Spec.map (CommRingCat.ofHom (f.comp τ.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) := by
    rw [← Spec.map_comp]; rfl
  have : IsIso (CommRingCat.ofHom τ.toAlgHom.toRingHom) :=
    (RingEquiv.toCommRingCatIso τ.toRingEquiv).isIso_hom
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

/-- A quasi-finite flat chart is joined to a chart centred at a closed point by a chain of translations -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {d : ℕ} (f : MvPolynomial (Fin d) K →ₐ[K] B) (hf : ChartGood f)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ f' : MvPolynomial (Fin d) K →ₐ[K] B, ChartChain f f' ∧ ChartGood f' ∧
      ∀ i : Fin d, f' (MvPolynomial.X i) ∈ q.asIdeal := by
  classical
  have hmax : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hq
  let _ := Ideal.Quotient.field q.asIdeal
  have : Module.Finite K (B ⧸ q.asIdeal) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ q.asIdeal)
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ q.asIdeal)).2
  have hc : ∀ i : Fin d, ∃ c : K, f (MvPolynomial.X i) - algebraMap K B c ∈ q.asIdeal := by
    intro i
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk q.asIdeal (f (MvPolynomial.X i)))
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc, sub_eq_zero]
    rfl
  choose c hc using hc

  let τ : ℕ → (MvPolynomial (Fin d) K ≃ₐ[K] MvPolynomial (Fin d) K) := fun k =>
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i => if (i : ℕ) < k then MvPolynomial.X i - MvPolynomial.C (c i) else MvPolynomial.X i)
      (MvPolynomial.aeval fun i => if (i : ℕ) < k then MvPolynomial.X i + MvPolynomial.C (c i) else MvPolynomial.X i)
      (by
        apply MvPolynomial.algHom_ext; intro i
        by_cases h : (i : ℕ) < k <;> simp [h])
      (by
        apply MvPolynomial.algHom_ext; intro i
        by_cases h : (i : ℕ) < k <;> simp [h])
  let g : ℕ → (MvPolynomial (Fin d) K →ₐ[K] B) := fun k => f.comp (τ k).toAlgHom
  have hg (k : ℕ) (i : Fin d) : g k (MvPolynomial.X i) =
      if (i : ℕ) < k then f (MvPolynomial.X i) - algebraMap K B (c i) else f (MvPolynomial.X i) := by
    by_cases h : (i : ℕ) < k <;> simp [g, τ, h, AlgEquiv.ofAlgHom]
  have hgood (k : ℕ) : ChartGood (g k) := chartGood_comp_algEquiv f (τ k) hf
  have hg0 : g 0 = f := by
    apply MvPolynomial.algHom_ext; intro i; rw [hg]; simp
  have hchain : ∀ k, k ≤ d → ChartChain f (g k) := by
    intro k
    induction k with
    | zero => intro _; rw [hg0]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine Relation.ReflTransGen.tail (ih (by omega)) ⟨hgood k, hgood (k + 1), ⟨k, by omega⟩, ?_⟩
      intro j hj
      have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      rw [hg, hg]
      by_cases h : (j : ℕ) < k
      · simp [h, show (j : ℕ) < k + 1 by omega]
      · simp [h, show ¬ (j : ℕ) < k + 1 by omega]
  refine ⟨g d, hchain d le_rfl, hgood d, fun i => ?_⟩
  rw [hg, if_pos i.isLt]
  exact hc i

end WeilConjectures.Etale
end

end
