-- Prove2me | solution 2 for LefebvreLemmas.ineq_weierstrass_product_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:49.902705+00:00
-- url     : https://prove2.me/submissions/c676d1a5-e276-445e-ba8b-010fb1faaa69

import Mathlib

set_option autoImplicit false

universe u

theorem solution {ι : Type u} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧
      ∏ i ∈ s, (1 - a i) ≤ Real.exp (-∑ i ∈ s, a i) := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hsum : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have haj0 := h0 j (Finset.mem_insert_self j s)
      have haj1 := h1 j (Finset.mem_insert_self j s)
      nlinarith [mul_nonneg haj0 hsum, mul_nonneg (sub_nonneg.2 haj1) (sub_nonneg.2 ih')]
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i hi
      linarith [h1 i hi]
    · intro i hi
      linarith [Real.add_one_le_exp (-a i)]
