-- Prove2me | solution 1 for LefebvreLemmas.ineq_weierstrass_product_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:49.445655+00:00
-- url     : https://prove2.me/submissions/93fa404b-a67c-46ce-bc81-7bde774bbfe3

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
    | @insert i s hi ih =>
      have ha := h0 i (Finset.mem_insert_self i s)
      have hb := h1 i (Finset.mem_insert_self i s)
      have hs := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj)) (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      have hz : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 - a i by linarith), mul_nonneg ha hz]
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (h1 i hi)) (fun i _ => Real.one_sub_le_exp_neg _)
