-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.mem_pow_of_algebraMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:53.144472+00:00
-- url     : https://prove2.me/submissions/f0bb85b4-0463-4ebd-97b2-860344425a7d

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.mem_pow_of_algebraMap_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

section Levelwise

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal A)

/-- Contraction of powers of an extended ideal along a flat map that is an isomorphism modulo the ideal -/
theorem _root_.solution [Module.Flat A S]
    (h1 : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (h2 : ∀ a : A, algebraMap A S a ∈ I.map (algebraMap A S) → a ∈ I)
    (n : ℕ) (a : A) (ha : algebraMap A S a ∈ I.map (algebraMap A S) ^ n) : a ∈ I ^ n := by
  classical
  rw [← Ideal.map_pow] at ha
  obtain ⟨p, z, g, hg⟩ := Submodule.mem_span_set'.mp ha
  have hgv : ∀ q, ∃ u ∈ I ^ n, algebraMap A S u = g q := fun q ↦ (g q).2
  choose u hu hgu using hgv

  let F : Unit ⊕ Fin p → A := Sum.elim (fun _ ↦ a) (fun q ↦ -u q)
  let X : Unit ⊕ Fin p → S := Sum.elim (fun _ ↦ 1) z
  have hrel : ∑ ι, F ι • X ι = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [F, X, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Algebra.smul_def, mul_one, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, sub_eq_zero, ← hg]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_eq_mul, ← hgu, mul_comm]
  obtain ⟨k, α, y, hxy, hFα⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := S) hrel
  have h1' : (1 : S) = ∑ j, α (Sum.inl ()) j • y j := hxy (Sum.inl ())
  have hαI : ∀ j, a * α (Sum.inl ()) j ∈ I ^ n := by
    intro j
    have := hFα j
    rw [Fintype.sum_sum_type] at this
    simp only [F, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      neg_mul, Finset.sum_neg_distrib] at this
    rw [add_neg_eq_zero] at this
    rw [this]
    exact Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_right _ _ (hu q)
  choose b hb using fun j ↦ h1 (y j)
  let v : A := ∑ j, α (Sum.inl ()) j * b j
  have hv : 1 - v ∈ I := by
    apply h2
    have : algebraMap A S (1 - v) = ∑ j, algebraMap A S (α (Sum.inl ()) j) *
        (y j - algebraMap A S (b j)) := by
      simp only [v, map_sub, map_one, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [h1']
      simp only [Algebra.smul_def]
    rw [this]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb j)
  have hav : a * v ∈ I ^ n := by
    simp only [v, Finset.mul_sum, ← mul_assoc]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (hαI j)

  set w := 1 - v with hw
  have hvw : v = 1 - w := by rw [hw]; ring
  have hgeom : a = a * w ^ n + a * v * ∑ i ∈ Finset.range n, w ^ i := by
    rw [hvw, mul_assoc, mul_comm (1 - w), geom_sum_mul_neg]
    ring
  rw [hgeom]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hv n)) (Ideal.mul_mem_right _ _ hav)

end Levelwise

variable {S : Type u} [CommRing S] (J : Ideal S)

end WeilConjectures.Etale.HenselNoeth
end

end
