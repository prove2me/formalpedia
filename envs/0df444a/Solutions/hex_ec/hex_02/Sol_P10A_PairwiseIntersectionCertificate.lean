-- Prove2me | solution 1 for P10A_PairwiseIntersectionCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:08:09.585413+00:00
-- url     : https://prove2.me/submissions/377dabde-14dc-4bba-bf19-d4c8c4d738c6

import Definitions.hex_b4.hex_29.Def_P10A_PairwiseIntersectionModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace P10AExpansion


lemma indicator_mul (a b : Bool) : indicator (a && b) = indicator a * indicator b := by
  cases a <;> cases b <;> norm_num [indicator]

lemma indicator_sq (a : Bool) : indicator a ^ 2 = indicator a := by
  cases a <;> norm_num [indicator]

theorem pointwise_expansion {ι α : Type*} (I : Finset ι) (a : ι → ℚ)
    (C : ι → α → Bool) (F : α → Bool) (x : α) :
    ((∑ i ∈ I, a i * indicator (C i x)) - indicator (F x)) ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, a i * a j * indicator (C i x && C j x)) -
        2 * (∑ i ∈ I, a i * indicator (C i x && F x)) + indicator (F x) := by
  classical
  have hsquare :
      (∑ i ∈ I, a i * indicator (C i x)) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, a i * a j * indicator (C i x && C j x) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [indicator_mul]
    ring
  have hcross :
      (∑ i ∈ I, a i * indicator (C i x)) * indicator (F x) =
        ∑ i ∈ I, a i * indicator (C i x && F x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [indicator_mul]
    ring
  have hf := indicator_sq (F x)
  nlinarith

theorem weighted_pair_intersection_formula {ι α : Type*} (I : Finset ι) (S : Finset α)
    (a : ι → ℚ) (C : ι → α → Bool) (F : α → Bool) :
    (∑ x ∈ S, ((∑ i ∈ I, a i * indicator (C i x)) - indicator (F x)) ^ 2) =
      (∑ i ∈ I, ∑ j ∈ I, a i * a j * (∑ x ∈ S, indicator (C i x && C j x))) -
        2 * (∑ i ∈ I, a i * (∑ x ∈ S, indicator (C i x && F x))) +
          (∑ x ∈ S, indicator (F x)) := by
  classical
  simp_rw [pointwise_expansion]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  · exact Finset.sum_comm

theorem sum_sq_zero_iff_pointwise_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℚ) :
    (∑ x ∈ S, (f x) ^ 2) = 0 ↔ ∀ x ∈ S, f x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      rw [Finset.sum_insert hx]
      constructor
      · intro h
        have hnonneg : 0 ≤ ∑ y ∈ S, (f y) ^ 2 :=
          Finset.sum_nonneg fun y _ => sq_nonneg (f y)
        have hx_sq : (f x) ^ 2 = 0 := by nlinarith [sq_nonneg (f x)]
        have hx_zero : f x = 0 := by nlinarith
        have hS_zero : (∑ y ∈ S, (f y) ^ 2) = 0 := by nlinarith
        intro y hy
        rcases Finset.mem_insert.mp hy with hyx | hyS
        · simpa [hyx] using hx_zero
        · exact ih.mp hS_zero y hyS
      · intro h
        have hx_zero : f x = 0 := h x (Finset.mem_insert_self x S)
        have hS_zero : (∑ y ∈ S, (f y) ^ 2) = 0 := by
          apply ih.mpr
          intro y hy
          exact h y (Finset.mem_insert_of_mem hy)
        rw [hx_zero, hS_zero]
        norm_num

theorem weighted_pair_intersection_zero_iff {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (S : Finset α) (a : ι → ℚ)
    (C : ι → α → Bool) (F : α → Bool) :
    (∑ i ∈ I, ∑ j ∈ I, a i * a j * (∑ x ∈ S, indicator (C i x && C j x))) -
      2 * (∑ i ∈ I, a i * (∑ x ∈ S, indicator (C i x && F x))) +
        (∑ x ∈ S, indicator (F x)) = 0 ↔
      ∀ x ∈ S, (∑ i ∈ I, a i * indicator (C i x)) = indicator (F x) := by
  rw [← weighted_pair_intersection_formula I S a C F]
  rw [sum_sq_zero_iff_pointwise_zero]
  simp only [sub_eq_zero]


end P10AExpansion

theorem solution {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (S : Finset α) (a : ι → ℚ)
    (C : ι → α → Bool) (F : α → Bool) :
    P10AExpansion.score I S a C F =
      (∑ x ∈ S, (P10AExpansion.approx I a C x - P10AExpansion.indicator (F x)) ^ 2) ∧
    (P10AExpansion.score I S a C F = 0 ↔
      ∀ x ∈ S, P10AExpansion.approx I a C x = P10AExpansion.indicator (F x)) := by
  constructor
  · simpa [P10AExpansion.score, P10AExpansion.approx] using
      (P10AExpansion.weighted_pair_intersection_formula I S a C F).symm
  · simpa [P10AExpansion.score, P10AExpansion.approx] using
      (P10AExpansion.weighted_pair_intersection_zero_iff I S a C F)
