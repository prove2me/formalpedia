-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:00:15.415253+00:00
-- url     : https://prove2.me/submissions/d69cbba4-5737-449e-9d2a-d0da88f05a2d

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.welfare y - I.welfare x ≤ I.revenue m x ∧ (1 - β) * I.revenue m x ≤ I.welfare x := by
  obtain ⟨hm, hx, -, hfull, hros, -⟩ := heq
  -- highest competing bid dominates every other bid and is nonnegative
  have hO0 : ∀ i j, 0 ≤ I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    rw [Finset.le_fold_max]; exact Or.inl le_rfl
  have hOge : ∀ i i' j, i' ≠ i → I.val i' j ≤ I.highestOther m i j := by
    intro i i' j hne
    have hb : I.val i' j ≤ I.bid m i' j := by
      unfold Instance.bid
      nlinarith [(hm i').1, hV.1 i' j]
    refine le_trans hb ?_
    unfold Instance.highestOther
    rw [Finset.le_fold_max]; exact Or.inr ⟨i', by simp [hne], le_rfl⟩
  -- per-item bound: any single value is at most W_j + P_j
  set W : S → ℝ := fun j => ∑ i, x i j * I.val i j with hW
  set P : S → ℝ := fun j => ∑ i, x i j * I.highestOther m i j with hP
  have hitem : ∀ (k : N) j, I.val k j ≤ W j + P j := by
    intro k j
    have h1 : I.val k j = ∑ i, x i j * I.val k j := by
      rw [← Finset.sum_mul, hfull j, one_mul]
    rw [h1, hW, hP, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      nlinarith [mul_nonneg (hx i j).1 (hO0 i j)]
    · have := hOge i k j (Ne.symm hik)
      nlinarith [mul_nonneg (hx i j).1 (hV.1 i j), mul_le_mul_of_nonneg_left this (hx i j).1]
  -- welfare of y ≤ Σ_j (W_j + P_j)
  have hy1 : I.welfare y ≤ ∑ j, (W j + P j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * (W j + P j) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hitem i j) (hy.1 i j).1
      _ = W j + P j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  have hWx : ∑ j, W j = I.welfare x := by
    unfold Instance.welfare; rw [hW]; exact Finset.sum_comm
  have hPx : (1 - β) * ∑ j, P j ≤ I.welfare x := by
    have : ∑ j, P j = ∑ i, ∑ j, x i j * I.highestOther m i j := by rw [hP]; exact Finset.sum_comm
    rw [this, Finset.mul_sum]
    unfold Instance.welfare
    exact Finset.sum_le_sum fun i _ => hros i
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hO0 i j)
  have hrevEq : I.revenue m x = ∑ j, P j := by
    unfold Instance.revenue
    simp only [hprice]
    rw [hP]; exact Finset.sum_comm
  rw [Finset.sum_add_distrib, hWx] at hy1
  rw [hrevEq]
  exact ⟨by linarith, hPx⟩
