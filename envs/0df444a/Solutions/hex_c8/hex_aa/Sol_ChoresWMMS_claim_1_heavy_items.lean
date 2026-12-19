-- Prove2me | solution 1 for ChoresWMMS.claim_1_heavy_items
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:55:55.774477+00:00
-- url     : https://prove2.me/submissions/74d5bad5-040b-4031-90ea-45af5d5d6281

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace C1H

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem bundle_le (I : Instance N M) (hI : I.Valid) (i : N) (hprop : WMMS I i = I.w i)
    (A : M → N) (hA : IsWMMSDefining I i A) (j : N) :
    I.cost i (bundle A j) ≤ I.w j := by
  have h := hA j
  rw [hprop, div_self (ne_of_gt (hI.1 i)), div_le_one (hI.1 j)] at h
  exact h

theorem item_le (I : Instance N M) (hI : I.Valid) (i : N) (hprop : WMMS I i = I.w i)
    (A : M → N) (hA : IsWMMSDefining I i A) (e : M) :
    I.v i e ≤ I.w (A e) := by
  have hb := bundle_le I hI i hprop A hA (A e)
  have hmem : e ∈ bundle A (A e) := by simp [bundle]
  have : I.v i e ≤ I.cost i (bundle A (A e)) := by
    unfold Instance.cost
    exact single_le_sum (fun x _ => hI.2 i x) hmem
  linarith

theorem heavy_sum (I : Instance N M) (hI : I.Valid) (i : N) (hprop : WMMS I i = I.w i)
    (A : M → N) (hA : IsWMMSDefining I i A) (r : ℝ) :
    ∑ e ∈ univ.filter (fun e => r < I.v i e), I.v i e ≤
      ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j := by
  calc ∑ e ∈ univ.filter (fun e => r < I.v i e), I.v i e
      ≤ ∑ e ∈ univ.filter (fun e => r < I.w (A e)), I.v i e := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [mem_filter, mem_univ, true_and] at he ⊢
          exact lt_of_lt_of_le he (item_le I hI i hprop A hA e)
        · intro e _ _; exact hI.2 i e
    _ = ∑ j ∈ univ.filter (fun j => r < I.w j), I.cost i (bundle A j) := by
        unfold Instance.cost bundle
        rw [sum_filter, sum_filter]
        rw [← sum_fiberwise univ A (fun e => if r < I.w (A e) then I.v i e else 0)]
        apply sum_congr rfl
        intro j _
        by_cases hj : r < I.w j
        · rw [if_pos hj, sum_filter, sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases he : A e = j
          · rw [if_pos he, if_pos he, he, if_pos hj]
          · rw [if_neg he, if_neg he]
        · rw [if_neg hj, sum_filter]
          apply sum_eq_zero
          intro e _
          by_cases he : A e = j
          · rw [if_pos he, he, if_neg hj]
          · rw [if_neg he]
    _ ≤ ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j :=
        sum_le_sum fun j _ => bundle_le I hI i hprop A hA j

end C1H
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C1H Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (hprop : WMMS I i = I.w i)
    (A : M → N) (hA : IsWMMSDefining I i A) (r : ℝ) (hr : 0 < r) :
    (∀ j, I.cost i (bundle A j) ≤ I.w j) ∧
    (∀ e, r < I.v i e → r < I.w (A e)) ∧
    ∑ e ∈ univ.filter (fun e => r < I.v i e), I.v i e ≤
      ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j ∧
    (2 * r) * ((univ.filter (fun e => 2 * r ≤ I.v i e)).card : ℝ) ≤
      ∑ j ∈ univ.filter (fun j => r < I.w j), I.w j := by
  refine ⟨bundle_le I hI i hprop A hA, fun e he => lt_of_lt_of_le he (item_le I hI i hprop A hA e),
    heavy_sum I hI i hprop A hA r, ?_⟩
  calc (2 * r) * ((univ.filter (fun e => 2 * r ≤ I.v i e)).card : ℝ)
      = ∑ e ∈ univ.filter (fun e => 2 * r ≤ I.v i e), 2 * r := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ univ.filter (fun e => 2 * r ≤ I.v i e), I.v i e := by
        apply sum_le_sum; intro e he; simp only [mem_filter] at he; exact he.2
    _ ≤ ∑ e ∈ univ.filter (fun e => r < I.v i e), I.v i e := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [mem_filter, mem_univ, true_and] at he ⊢
          linarith
        · intro e _ _; exact hI.2 i e
    _ ≤ _ := heavy_sum I hI i hprop A hA r
