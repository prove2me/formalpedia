-- Prove2me | solution 1 for QuadraticInterpolationTrace.split_quadratic_trace_and_eval
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T12:54:15.597861+00:00
-- url     : https://prove2.me/submissions/bae1420a-794e-478d-9192-dead2937a2d6

import Mathlib

open Polynomial

namespace QuadraticInterpolationTrace

variable {R : Type*} [CommRing R]

private theorem pair_coprime (a b u : R) (hu : u * (a - b) = 1) :
    IsCoprime (X - C a : R[X]) (X - C b) := by
  refine ⟨-C u, C u, ?_⟩
  calc
    _ = C (u * (a - b)) := by simp only [map_mul, map_sub]; ring
    _ = 1 := by rw [hu, map_one]

private theorem pair_dvd_of_eval_zero (a b u : R) (hu : u * (a - b) = 1)
    (P : R[X]) (ha : P.eval a = 0) (hb : P.eval b = 0) :
    (X - C a) * (X - C b) ∣ P :=
  (pair_coprime a b u hu).mul_dvd (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hb)

private noncomputable def affine (b u s t : R) : R[X] :=
  C t + C (u * (s - t)) * (X - C b)

private theorem eval_affine_left (a b u s t : R) (hu : u * (a - b) = 1) :
    (affine b u s t).eval a = s := by
  simp only [affine, eval_add, eval_C, eval_mul, eval_sub, eval_X]
  linear_combination (s - t) * hu

private theorem eval_affine_right (b u s t : R) :
    (affine b u s t).eval b = t := by
  simp [affine]

/-- On every root of a split quadratic with unit root difference, evaluation is affine. -/
private theorem eval_of_mul_sub_eq_zero (P : R[X]) (a b u x : R) (hu : u * (a - b) = 1)
    (hx : (x - a) * (x - b) = 0) :
    P.eval x = P.eval b + u * (P.eval a - P.eval b) * (x - b) := by
  let Q := affine b u (P.eval a) (P.eval b)
  have ha : (P - Q).eval a = 0 := by
    rw [eval_sub, eval_affine_left a b u _ _ hu, sub_self]
  have hb : (P - Q).eval b = 0 := by
    rw [eval_sub, eval_affine_right, sub_self]
  obtain ⟨H, hH⟩ := pair_dvd_of_eval_zero a b u hu (P - Q) ha hb
  have he := congrArg (eval x) hH
  simp only [eval_sub, eval_mul, eval_X, eval_C, hx, zero_mul] at he
  rw [sub_eq_zero.mp he]
  simp [Q, affine]

/-- A polynomial cannot make a Boolean choice at an extra square root of unity. -/
private theorem no_boolean_choice_at_extra_root (P : R[X]) (u x : R) (hu : u * 2 = 1)
    (hx : x ^ 2 = 1) (hx₁ : x ≠ 1) (hx₂ : x ≠ -1)
    (hpos : P.eval 1 = 1) (hneg : P.eval (-1) = 0) :
    P.eval x ≠ 0 ∧ P.eval x ≠ 1 := by
  have hsep : u * (1 - (-1) : R) = 1 := by
    rw [show (1 - (-1) : R) = 2 by ring, hu]
  have hroot : (x - 1) * (x - (-1)) = 0 := by linear_combination hx
  have he := eval_of_mul_sub_eq_zero P 1 (-1) u x hsep hroot
  rw [hpos, hneg] at he
  have hlinear : 2 * P.eval x = x + 1 := by linear_combination 2 * he + (x + 1) * hu
  constructor
  · intro hz
    apply hx₂
    linear_combination -hlinear + 2 * hz
  · intro hone
    apply hx₁
    linear_combination -hlinear + 2 * hone

private noncomputable def evalPair (a b : R) :
    AdjoinRoot ((X - C a) * (X - C b)) →ₐ[R] R × R :=
  (AdjoinRoot.liftAlgHom _ (AlgHom.id R R) a (by simp)).prod
    (AdjoinRoot.liftAlgHom _ (AlgHom.id R R) b (by simp))

private theorem evalPair_mk (a b : R) (P : R[X]) :
    evalPair a b (AdjoinRoot.mk _ P) = (P.eval a, P.eval b) := by
  simp [evalPair, AdjoinRoot.liftAlgHom_mk, eval₂_id]

/-- The split quadratic quotient is a product algebra when the root difference is a unit. -/
private noncomputable def splitEquiv (a b u : R) (hu : u * (a - b) = 1) :
    AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R := by
  apply AlgEquiv.ofBijective (evalPair a b)
  constructor
  · intro f g h
    obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective f
    obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective g
    rw [evalPair_mk, evalPair_mk, Prod.mk.injEq] at h
    apply AdjoinRoot.mk_eq_mk.mpr
    exact pair_dvd_of_eval_zero a b u hu (F - G)
      (by rw [eval_sub, h.1, sub_self]) (by rw [eval_sub, h.2, sub_self])
  · rintro ⟨s, t⟩
    refine ⟨AdjoinRoot.mk _ (affine b u s t), ?_⟩
    rw [evalPair_mk, eval_affine_left a b u _ _ hu, eval_affine_right]

private theorem splitEquiv_mk (a b u : R) (hu : u * (a - b) = 1) (P : R[X]) :
    splitEquiv a b u hu (AdjoinRoot.mk _ P) = (P.eval a, P.eval b) :=
  evalPair_mk a b P

/-- The multiplication trace on the split quadratic quotient is the sum of two evaluations. -/
private theorem trace_split_quadratic (a b u : R) (hu : u * (a - b) = 1) (P : R[X]) :
    Algebra.trace R (AdjoinRoot ((X - C a) * (X - C b))) (AdjoinRoot.mk _ P) =
      P.eval a + P.eval b := by
  rw [← Algebra.trace_eq_of_algEquiv (splitEquiv a b u hu), splitEquiv_mk, Algebra.trace_prod_apply]
  simp

private theorem split_quadratic_trace_and_eval {R : Type*} [CommRing R] (a b u : R)
    (hu : u * (a - b) = 1) :
    (∃ e : AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R,
      ∀ P : R[X], e (AdjoinRoot.mk _ P) = (P.eval a, P.eval b)) ∧
    (∀ P : R[X],
      Algebra.trace R (AdjoinRoot ((X - C a) * (X - C b))) (AdjoinRoot.mk _ P) =
        P.eval a + P.eval b) ∧
    (∀ (P : R[X]) (x : R), (x - a) * (x - b) = 0 →
      P.eval x = P.eval b + u * (P.eval a - P.eval b) * (x - b)) := by
  exact ⟨⟨splitEquiv a b u hu, splitEquiv_mk a b u hu⟩,
    trace_split_quadratic a b u hu,
    fun P x hx => eval_of_mul_sub_eq_zero P a b u x hu hx⟩

end QuadraticInterpolationTrace

theorem solution {R : Type*} [CommRing R] (a b u : R)
    (hu : u * (a - b) = 1) :
    (∃ e : AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R,
      ∀ P : R[X], e (AdjoinRoot.mk _ P) = (P.eval a, P.eval b)) ∧
    (∀ P : R[X],
      Algebra.trace R (AdjoinRoot ((X - C a) * (X - C b))) (AdjoinRoot.mk _ P) =
        P.eval a + P.eval b) ∧
    (∀ (P : R[X]) (x : R), (x - a) * (x - b) = 0 →
      P.eval x = P.eval b + u * (P.eval a - P.eval b) * (x - b)) := by
  exact QuadraticInterpolationTrace.split_quadratic_trace_and_eval a b u hu
