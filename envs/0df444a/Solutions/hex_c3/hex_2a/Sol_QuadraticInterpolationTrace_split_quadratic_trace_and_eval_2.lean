-- Prove2me | solution 2 for QuadraticInterpolationTrace.split_quadratic_trace_and_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:10:19.417713+00:00
-- url     : https://prove2.me/submissions/08241720-7725-4457-ac41-b85fdbe1bfee

import Mathlib
open Polynomial
theorem solution {R : Type*} [CommRing R] (a b u : R)
    (hu : u * (a - b) = 1) :
    (∃ e : AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R,
      ∀ P : R[X], e (AdjoinRoot.mk _ P) = (P.eval a, P.eval b)) ∧
    (∀ P : R[X],
      Algebra.trace R (AdjoinRoot ((X - C a) * (X - C b))) (AdjoinRoot.mk _ P) =
        P.eval a + P.eval b) ∧
    (∀ (P : R[X]) (x : R), (x - a) * (x - b) = 0 →
      P.eval x = P.eval b + u * (P.eval a - P.eval b) * (x - b)) := by
  have hab : IsCoprime (X - C a : R[X]) (X - C b) := by
    refine ⟨-C u, C u, ?_⟩
    have : C (u * (a - b)) = (1 : R[X]) := by rw [hu]; simp
    rw [C_mul, C_sub] at this
    linear_combination this
  have key : ∃ e : AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R,
      ∀ P : R[X], e (AdjoinRoot.mk _ P) = (P.eval a, P.eval b) := by
    let f : AdjoinRoot ((X - C a) * (X - C b)) →ₐ[R] R × R :=
      AdjoinRoot.liftAlgHom _ (Algebra.ofId R (R × R)) (a, b) (by
        simp [Prod.ext_iff])
    have hf : ∀ P : R[X], f (AdjoinRoot.mk _ P) = (P.eval a, P.eval b) := by
      intro P
      simp only [f, AdjoinRoot.liftAlgHom_mk]
      show eval₂ (algebraMap R (R × R)) (a, b) P = _
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [eval₂_add, hp, hq]; simp [Prod.ext_iff]
      | monomial n c => simp [eval₂_monomial, Prod.ext_iff]
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [hf] at hy
      simp only [Prod.mk_eq_zero] at hy
      have h1 : (X - C a) ∣ P := dvd_iff_isRoot.2 hy.1
      have h2 : (X - C b) ∣ P := dvd_iff_isRoot.2 hy.2
      exact (AdjoinRoot.mk_eq_zero).2 (hab.mul_dvd h1 h2)
    have hsurj : Function.Surjective f := by
      rintro ⟨r, s⟩
      refine ⟨AdjoinRoot.mk _ (C (u * (r - s)) * (X - C b) + C s), ?_⟩
      rw [hf]
      simp [Prod.ext_iff]
      linear_combination (r - s) * hu
    exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
  refine ⟨key, ?_, ?_⟩
  · intro P
    obtain ⟨e, he⟩ := key
    rw [← Algebra.trace_eq_of_algEquiv e, he, Algebra.trace_prod_apply]
    simp
  · intro P x hx
    have hP : P = (X - C b) * (P /ₘ (X - C b)) + C (P.eval b) := by
      have h1 := modByMonic_add_div P (X - C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h1
      rw [add_comm] at h1; exact h1.symm
    set Q := P /ₘ (X - C b)
    have ha : P.eval a = (a - b) * Q.eval a + P.eval b := by
      conv_lhs => rw [hP]
      simp
    have hx' : P.eval x = (x - b) * Q.eval x + P.eval b := by
      conv_lhs => rw [hP]
      simp
    obtain ⟨w, hw⟩ := sub_dvd_eval_sub x a Q
    have hQa : Q.eval a = u * (P.eval a - P.eval b) := by
      rw [ha]; linear_combination (-(Q.eval a)) * hu
    rw [hx']
    have : (x - b) * Q.eval x = (x - b) * Q.eval a := by
      have : (x - b) * (Q.eval x - Q.eval a) = 0 := by
        rw [hw]; linear_combination w * hx
      linear_combination this
    rw [this, hQa]; ring
