-- Prove2me | solution 1 for PvsNP.GrowingOrModeBarrier.scalar_affine_growing_interval_unique
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:32:43.131718+00:00
-- url     : https://prove2.me/submissions/a66755f6-d411-4a71-b784-b0b0cea904fa

import Mathlib

set_option autoImplicit false

namespace PvsNP.GrowingOrModeBarrier

open Polynomial

/-- The support of this profile is the interval produced by the Boolean
rule u'(x) = u(x) OR u(x-1) from a single occupied site. -/
noncomputable def profile {F : Type} [Semiring F] : ℕ → F[X]
  | 0 => 1
  | t+1 => X * profile t + 1

theorem profile_coeff {F : Type} [Semiring F] (t x : ℕ) :
    (profile (F := F) t).coeff x = if x ≤ t then 1 else 0 := by
  induction t generalizing x with
  | zero => by_cases h : x = 0 <;> simp [profile, coeff_one, h]
  | succ t ih =>
    cases x with
    | zero => simp [profile]
    | succ x => simp [profile, coeff_X_mul, coeff_one, ih]

theorem profile_sum {F : Type} [Semiring F] (t : ℕ) :
    profile (F := F) t = ∑ i ∈ Finset.range (t+1), X^i := by
  induction t with
  | zero => simp [profile]
  | succ t ih =>
    rw [profile, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero]


private theorem profile_ne_zero {F : Type} [Semiring F] [Nontrivial F] (t : ℕ) :
    profile (F := F) t ≠ 0 := by
  intro zero
  have const := congrArg (fun p : F[X] => p.coeff 0) zero
  simp [profile_coeff] at const

private theorem profile_degree {F : Type} [Field F] (t : ℕ) :
    (profile (F := F) t).natDegree = t := by
  induction t with
  | zero => simp [profile]
  | succ t ih =>
    have degree : (X * profile (F := F) t).natDegree = t+1 := by
      rw [natDegree_mul X_ne_zero (profile_ne_zero t), natDegree_X, ih, Nat.add_comm]
    rw [profile, natDegree_add_eq_left_of_natDegree_lt, degree]
    simp [degree]

private theorem profile_trailing {F : Type} [Field F] (t : ℕ) :
    (profile (F := F) t).natTrailingDegree = 0 := by
  apply natTrailingDegree_eq_zero.mpr
  right
  simp [profile_coeff]

/-- Clearing any number of negative Laurent exponents still leaves an
impossible polynomial identity for a nontrivial growing OR profile. -/
theorem no_scalar_mode {F : Type} [Field F] (t denominatorShift : ℕ) (positive : 0 < t)
    (multiplier : F[X]) :
    multiplier * profile t ≠ X^denominatorShift * profile (t+1) := by
  intro accepted
  let quotient := multiplier - X^denominatorShift * X
  have monomial : quotient * profile t = (X : F[X])^denominatorShift := by
    dsimp [quotient]
    rw [sub_mul, accepted, profile, mul_add]
    ring
  have nonzero : quotient ≠ 0 := by
    intro empty
    have power : (X : F[X])^denominatorShift ≠ 0 := pow_ne_zero _ X_ne_zero
    exact power (by simpa [empty] using monomial.symm)
  have degree := congrArg natDegree monomial
  have trailing := congrArg natTrailingDegree monomial
  rw [natDegree_mul nonzero (profile_ne_zero t), profile_degree, natDegree_X_pow] at degree
  rw [natTrailingDegree_mul nonzero (profile_ne_zero t), profile_trailing,
    natTrailingDegree_X_pow] at trailing
  have order := natTrailingDegree_le_natDegree quotient
  omega

/-- An absolute affine forcing profile can match at most one translate of
the growing OR row for a fixed scalar kernel and a fixed tick. -/
theorem translated_affine_matches_unique {F : Type} [Field F] (t denominatorShift a b : ℕ)
    (positive : 0 < t) (multiplier forcing : F[X])
    (first : multiplier * (X^a * profile t) + forcing =
      X^denominatorShift * (X^a * profile (t+1)))
    (second : multiplier * (X^b * profile t) + forcing =
      X^denominatorShift * (X^b * profile (t+1))) : a = b := by
  let difference := X^denominatorShift * profile (t+1) - multiplier * profile t
  have live : difference ≠ 0 := by
    intro zero
    exact no_scalar_mode t denominatorShift positive multiplier (sub_eq_zero.mp zero).symm
  have equality : X^a * difference = X^b * difference := by
    dsimp [difference]
    linear_combination -first + second
  have degree := congrArg natDegree equality
  rw [natDegree_X_pow_mul a live, natDegree_X_pow_mul b live] at degree
  omega

#print axioms no_scalar_mode
#print axioms translated_affine_matches_unique

end PvsNP.GrowingOrModeBarrier

open Polynomial PvsNP.GrowingOrModeBarrier

theorem solution {F : Type} [Field F] (t denominatorShift a b : ℕ)
    (positive : 0 < t) (multiplier forcing : F[X])
    (first : multiplier * (X^a * (∑ i ∈ Finset.range (t+1), X^i)) + forcing =
      X^denominatorShift * (X^a * (∑ i ∈ Finset.range (t+2), X^i)))
    (second : multiplier * (X^b * (∑ i ∈ Finset.range (t+1), X^i)) + forcing =
      X^denominatorShift * (X^b * (∑ i ∈ Finset.range (t+2), X^i))) : a = b := by
  have firstMatch := first
  have secondMatch := second
  rw [← profile_sum t, ← profile_sum (t+1)] at firstMatch secondMatch
  exact translated_affine_matches_unique t denominatorShift a b positive multiplier forcing
    firstMatch secondMatch
