-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:51:42.856494+00:00
-- url     : https://prove2.me/submissions/4677c619-a487-4746-9e0b-1e744f141eda

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_99.hex_7e.Thm_AutobidInapprox_welfare_loss_le_inefficient_competing_bids

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain ⟨hm, hx, -, -, hros, -⟩ := heq
  have hb := welfare_loss_le_inefficient_competing_bids I hv m (fun i => (hm i).1) x ⟨hx, hfull⟩
  refine hb.trans (Finset.sum_le_sum fun i _ => ?_)
  have hho0 : ∀ j, 0 ≤ I.highestOther m i j := fun j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hhop : ∀ j, I.highestOther m i j ≤ I.price m i j := fun j => le_max_right _ _
  split_ifs with hex
  · calc ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x i j * I.highestOther m i j else 0)
        ≤ ∑ j, x i j * I.price m i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (hhop j) (hx i j).1
          · exact mul_nonneg (hx i j).1 ((hho0 j).trans (hhop j))
      _ ≤ ∑ j, x i j * I.val i j := hros i
  · push Not at hex
    refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    split_ifs with hlt
    · have : x i j = 0 := le_antisymm (not_lt.1 fun h => absurd hlt (not_lt.2 (hex j h)))
        (hx i j).1
      rw [this, zero_mul]
    · rfl
