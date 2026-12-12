-- Prove2me | solution 1 for ConitzerFPPE.Core.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:05:00.538277+00:00
-- url     : https://prove2.me/submissions/87abfff0-b761-40fa-9078-acad0fb282f7

import Definitions.hex_8a.hex_59.Def_ConitzerFPPE_Core_IsFPPE
import Definitions.hex_10.hex_ea.Def_ConitzerFPPE_Core_revenue

open scoped BigOperators
open ConitzerFPPE.Core

private theorem bid_le_price {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (γ : N → ℝ) (i : N) (j : M) :
    γ i * P.v i j ≤ price P γ j := by
  classical
  unfold price
  exact Finset.le_sup' (f := fun k : Option N =>
    match k with
    | none => 0
    | some k => γ k * P.v k j) (Finset.mem_univ (some i))

private theorem price_nonneg {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (γ : N → ℝ) (j : M) :
    0 ≤ price P γ j := by
  classical
  unfold price
  exact Finset.le_sup' (f := fun k : Option N =>
    match k with
    | none => 0
    | some k => γ k * P.v k j) (Finset.mem_univ none)

private theorem revenue_eq_sum_price {N M : Type*} [Fintype N] [Fintype M]
    {P : MultPacing.Existence.PacingGame N M} {γ : N → ℝ} {z : N → M → ℝ}
    (hz : IsBFPM P γ z) : revenue P γ z = ∑ j, price P γ j := by
  simp only [revenue, spend]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  by_cases hpositive : 0 < price P γ j
  · rw [hz.positive_price_clearance j hpositive, one_mul]
  · rw [le_antisymm (le_of_not_gt hpositive) (price_nonneg P γ j), mul_zero]

theorem solution {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (α : N → ℝ) (x : N → M → ℝ)
    (h : IsFPPE P α x) :
    ∀ (β : N → ℝ) (y : N → M → ℝ),
      IsBFPM P β y → revenue P β y ≤ revenue P α x := by
  classical
  intro β y hβ
  rcases h with ⟨hα, no_slack⟩
  let raised := Finset.univ.filter fun i => α i < β i
  let groupSpend (γ : N → ℝ) (z : N → M → ℝ) (j : M) :=
    ∑ i ∈ raised, z i j * price P γ j
  have group_budget : (∑ i ∈ raised, spend P β y i) ≤ ∑ i ∈ raised, spend P α x i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hlt : α i < 1 := (Finset.mem_filter.mp hi).2.trans_le (hβ.multiplier_bounds i).2
    have hspent : spend P α x i = P.B i :=
      le_antisymm (hα.budget_feasible i) (le_of_not_gt fun hslack => hlt.ne (no_slack i hslack))
    rw [hspent]
    exact hβ.budget_feasible i
  have total_group : (∑ j, groupSpend β y j) ≤ ∑ j, groupSpend α x j := by
    simpa only [groupSpend, spend, Finset.sum_comm (s := Finset.univ) (t := raised)] using
      group_budget
  -- At a higher price the raised bidders take the entire good in the BFPM.
  -- At any other price they made no positive payment on that good in the FPPE.
  have group_comparison (j : M) :
      groupSpend α x j ≤ groupSpend β y j ∧
        (price P α j < price P β j → groupSpend α x j < groupSpend β y j) := by
    by_cases hprice : price P α j < price P β j
    · have hallocation : (∑ i ∈ raised, y i j) = 1 := by
        calc
          (∑ i ∈ raised, y i j) = ∑ i, y i j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have hmult : β i ≤ α i := le_of_not_gt fun hlt =>
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
            refine le_antisymm (le_of_not_gt fun hpos => hprice.not_ge ?_)
              (hβ.allocation_bounds i j).1
            calc
              price P β j = β i * P.v i j := (hβ.highest_bidder i j hpos).symm
              _ ≤ α i * P.v i j := mul_le_mul_of_nonneg_right hmult (P.v_nonneg i j)
              _ ≤ price P α j := bid_le_price P α i j
          _ = 1 := hβ.positive_price_clearance j ((price_nonneg P α j).trans_lt hprice)
      have hpayment : groupSpend β y j = price P β j := by
        dsimp only [groupSpend]
        rw [← Finset.sum_mul, hallocation, one_mul]
      have hbound : groupSpend α x j ≤ price P α j := by
        have hshare : (∑ i ∈ raised, x i j) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ raised)
            fun i _ _ => (hα.allocation_bounds i j).1).trans (hα.no_overselling j)
        dsimp only [groupSpend]
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hshare (price_nonneg P α j)
      have hstrict : groupSpend α x j < groupSpend β y j := by
        rw [hpayment]
        exact hbound.trans_lt hprice
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have hzero : groupSpend α x j = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases halloc : 0 < x i j
        · have hval_zero : P.v i j = 0 := by
            refine le_antisymm (le_of_not_gt fun hval => hprice ?_) (P.v_nonneg i j)
            calc
              price P α j = α i * P.v i j := (hα.highest_bidder i j halloc).symm
              _ < β i * P.v i j := mul_lt_mul_of_pos_right (Finset.mem_filter.mp hi).2 hval
              _ ≤ price P β j := bid_le_price P β i j
          rw [← hα.highest_bidder i j halloc, hval_zero, mul_zero, mul_zero]
        · rw [le_antisymm (le_of_not_gt halloc) (hα.allocation_bounds i j).1, zero_mul]
      have hnonneg : 0 ≤ groupSpend β y j :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hβ.allocation_bounds i j).1 (price_nonneg P β j)
      exact ⟨hzero ▸ hnonneg, fun hlt => (hprice hlt).elim⟩
  have price_le (j : M) : price P β j ≤ price P α j := by
    refine le_of_not_gt fun hj => ?_
    have hstrict : (∑ k, groupSpend α x k) < ∑ k, groupSpend β y k :=
      Finset.sum_lt_sum (fun k _ => (group_comparison k).1)
        ⟨j, Finset.mem_univ j, (group_comparison j).2 hj⟩
    exact (not_lt_of_ge total_group) hstrict
  rw [revenue_eq_sum_price hβ, revenue_eq_sum_price hα]
  exact Finset.sum_le_sum fun j _ => price_le j
