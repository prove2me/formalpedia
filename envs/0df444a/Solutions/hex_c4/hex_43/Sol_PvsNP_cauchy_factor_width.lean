-- Prove2me | solution 1 for PvsNP.cauchy_factor_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:10:11.601978+00:00
-- url     : https://prove2.me/submissions/1b5a19e3-445a-4be2-9139-cde07c468d46

import Mathlib

set_option autoImplicit false

namespace PvsNP.CauchyInverseSeam

open Polynomial
open scoped BigOperators

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

private noncomputable def numerator [DecidableEq J] (b : J → F) (weights : J → F) : F[X] :=
  ∑ j, C (weights j) * ∏ i ∈ Finset.univ.erase j, (X + C (b i))

private theorem numerator_degree [DecidableEq J] (b : J → F) (weights : J → F) :
    (numerator b weights).natDegree ≤ Fintype.card J - 1 := by
  classical
  unfold numerator
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase j, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    _ = _ := by simp

omit [Fintype I] in
private theorem numerator_eval [DecidableEq J] (a : I → F) (b : J → F) (weights : J → F) (x : I)
    (nonzero : ∀ i j, a i + b j ≠ 0) :
    (numerator b weights).eval (a x) = (∑ j, (a x + b j)⁻¹ * weights j) * ∏ j, (a x + b j) := by
  classical
  unfold numerator
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase Finset.univ (fun i => a x+b i) (Finset.mem_univ j)]
  field_simp [nonzero x j]

private theorem numerator_eval_pole [DecidableEq J] (b : J → F) (weights : J → F) (j : J) :
    (numerator b weights).eval (-b j) = weights j * ∏ i ∈ Finset.univ.erase j, (-b j + b i) := by
  classical
  unfold numerator
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  apply Finset.sum_eq_single j
  · intro k _ different
    have member : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm different, Finset.mem_univ j⟩
    rw [Finset.prod_eq_zero member (by simp), mul_zero]
  · simp

private theorem cauchy_zero_kernel [DecidableEq J] (a : I → F) (b : J → F) (weights : J → F)
    (rowDistinct : Function.Injective a) (colDistinct : Function.Injective b)
    (nonzero : ∀ i j, a i + b j ≠ 0) (enoughRows : Fintype.card J ≤ Fintype.card I)
    (kernel : ∀ x, (∑ j, (a x + b j)⁻¹ * weights j) = 0) : weights = 0 := by
  classical
  funext j
  have colsPositive : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have pZero : numerator b weights = 0 := by
    by_contra different
    have roots : Finset.univ.image a ⊆ (numerator b weights).roots.toFinset := by
      intro root found
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp found
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots different).mpr
      change (numerator b weights).eval (a x) = 0
      rw [numerator_eval a b weights x nonzero, kernel x, zero_mul]
    have rootCount : Fintype.card I ≤ (numerator b weights).natDegree := by
      calc
        _ = (Finset.univ.image a).card := by rw [Finset.card_image_of_injective _ rowDistinct, Finset.card_univ]
        _ ≤ (numerator b weights).roots.toFinset.card := Finset.card_le_card roots
        _ ≤ (numerator b weights).roots.card := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
    have degreeBound := numerator_degree b weights
    omega
  have evaluated := numerator_eval_pole b weights j
  rw [pZero, Polynomial.eval_zero] at evaluated
  have nonzeroProduct : (∏ i ∈ Finset.univ.erase j, (-b j + b i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i member equal
    have different : i ≠ j := (Finset.mem_erase.mp member).1
    apply different
    apply colDistinct
    linear_combination equal
  exact (mul_eq_zero.mp evaluated.symm).resolve_right nonzeroProduct

/-- A rectangular reciprocal matrix has full column rank if at least as
many distinct row addresses as column poles are present. -/
theorem rank_reciprocal_full_columns (a : I → F) (b : J → F)
    (rowDistinct : Function.Injective a) (colDistinct : Function.Injective b)
    (nonzero : ∀ i j, a i + b j ≠ 0) (enoughRows : Fintype.card J ≤ Fintype.card I) :
    (Matrix.of (fun i j => (a i + b j)⁻¹)).rank = Fintype.card J := by
  classical
  let matrix : Matrix I J F := Matrix.of (fun i j => (a i + b j)⁻¹)
  have injective : Function.Injective matrix.mulVecLin := by
    apply (injective_iff_map_eq_zero matrix.mulVecLin).mpr
    intro weights zero
    apply cauchy_zero_kernel a b weights rowDistinct colDistinct nonzero enoughRows
    intro x
    exact congrFun zero x
  change matrix.rank = Fintype.card J
  rw [Matrix.rank, LinearMap.finrank_range_of_inj injective, Module.finrank_pi]

/-- Any factorization of this reciprocal matrix has at least as many
intermediate coordinates as there are columns. -/
theorem card_le_of_reciprocal_factorization {K : Type} [Fintype K]
    (a : I → F) (b : J → F)
    (rowDistinct : Function.Injective a) (colDistinct : Function.Injective b)
    (nonzero : ∀ i j, a i + b j ≠ 0) (enoughRows : Fintype.card J ≤ Fintype.card I)
    (left : Matrix I K F) (right : Matrix K J F)
    (factorization : left * right = Matrix.of (fun i j => (a i + b j)⁻¹)) :
    Fintype.card J ≤ Fintype.card K := by
  calc
    Fintype.card J = (left * right).rank := by
      rw [factorization, rank_reciprocal_full_columns a b rowDistinct colDistinct nonzero enoughRows]
    _ ≤ left.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card K := Matrix.rank_le_card_width _

end PvsNP.CauchyInverseSeam

theorem solution {F I J : Type} [Field F] [Fintype I] [Fintype J] {K : Type} [Fintype K]
    (a : I → F) (b : J → F)
    (rowDistinct : Function.Injective a) (colDistinct : Function.Injective b)
    (nonzero : ∀ i j, a i + b j ≠ 0) (enoughRows : Fintype.card J ≤ Fintype.card I)
    (left : Matrix I K F) (right : Matrix K J F)
    (factorization : left * right = Matrix.of (fun i j => (a i + b j)⁻¹)) :
    Fintype.card J ≤ Fintype.card K := by
  exact PvsNP.CauchyInverseSeam.card_le_of_reciprocal_factorization a b rowDistinct colDistinct nonzero enoughRows left right factorization
