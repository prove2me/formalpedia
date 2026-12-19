-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_winners_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:08:37.151658+00:00
-- url     : https://prove2.me/submissions/4c7053ac-e1b7-4a9d-8be2-843e457e9ba6

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_99.hex_7e.Thm_AutobidInapprox_welfare_loss_le_inefficient_competing_bids

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) :
    (1 - β) * (I.optAllocWelfare - I.welfare x) ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain ⟨hm, hx, -, hfull, hros, -⟩ := heq
  have hb := welfare_loss_le_inefficient_competing_bids I hv m (fun i => (hm i).1) x ⟨hx, hfull⟩
  have h1β : 0 ≤ 1 - β := by linarith
  refine (mul_le_mul_of_nonneg_left hb h1β).trans ?_
  rw [Finset.mul_sum]
  have hp0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hex
  · calc (1 - β) * ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x i j * I.highestOther m i j else 0)
        ≤ (1 - β) * ∑ j, x i j * I.highestOther m i j := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) h1β
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hx i j).1 (hp0 i j)
      _ ≤ ∑ j, x i j * I.val i j := hros i
  · push Not at hex
    refine le_of_eq ?_
    rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    split_ifs with hlt
    · have : x i j = 0 := le_antisymm (not_lt.1 fun h => absurd hlt (not_lt.2 (hex j h)))
        (hx i j).1
      rw [this, zero_mul]
    · rfl
