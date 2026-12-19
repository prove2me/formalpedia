-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_winners_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:47:04.964388+00:00
-- url     : https://prove2.me/submissions/1ce0dfd0-079c-4103-ac89-a8ca1828b66b

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (1 - β) * ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have h1β : 0 ≤ 1 - β := by linarith
  have h1β' : 0 < 1 - β := by linarith
  have hMβ : 0 ≤ ρ - 1 := by linarith
  -- Step 1: per-share charging
  have hstep : ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
    rw [welfare_loss_eq I x ⟨hx, hfull⟩, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
    have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
    split_ifs with hlt
    · rcases (hx i j).1.lt_or_eq with hpos | hz
      · obtain ⟨i', -, hi'⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
        rw [← hvb] at hi'
        have hne : i' ≠ i := by rintro rfl; rw [hi'] at hlt; exact lt_irrefl _ hlt
        have hbid : I.bid m i' j ≤ I.highestOther m i j :=
          (Finset.le_fold_max (I.bid m i' j)).2
            (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
        have htopi := htop i j hpos i'
        unfold Instance.bid at hbid htopi
        have h1 : vb ≤ I.highestOther m i j := by
          rw [hi']; nlinarith [(hm i').1, hv i' j]
        have h2 : vb ≤ ρ * I.val i j := by
          rcases (hv i j).lt_or_eq with hvpos | hv0
          · rw [hi']; exact hρ i i' j hvpos
          · exfalso
            rw [← hv0, mul_zero] at htopi
            have h3 : (1 - β) * vb ≤ 0 := by
              rw [hi']; nlinarith [(hm i').1, hv i' j, mul_nonneg h1β (hv i' j)]
            have : vb ≤ 0 := by
              by_contra hc; push Not at hc; nlinarith [mul_pos h1β' hc]
            rw [← hv0] at hlt; linarith
        have key : ρ * (vb - I.val i j) ≤ (ρ - 1) * I.highestOther m i j := by
          nlinarith
        calc ρ * (x i j * (vb - I.val i j)) = x i j * (ρ * (vb - I.val i j)) := by ring
          _ ≤ x i j * ((ρ - 1) * I.highestOther m i j) :=
            mul_le_mul_of_nonneg_left key (hx i j).1
          _ = (ρ - 1) * (x i j * I.highestOther m i j) := by ring
      · rw [← hz]; simp
    · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
      rw [this, sub_self, mul_zero, mul_zero, mul_zero]
  -- Step 2: approximate RoS for the inefficient winners
  have hW : (1 - β) * ∑ i, ∑ j, (if I.val i j <
        Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then x i j * I.highestOther m i j else 0) ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hex
    · calc (1 - β) * ∑ j, (if I.val i j <
              Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
            then x i j * I.highestOther m i j else 0)
          ≤ (1 - β) * ∑ j, x i j * I.highestOther m i j := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) h1β
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hx i j).1 (hho0 i j)
        _ ≤ ∑ j, x i j * I.val i j := hros i
    · push Not at hex
      refine le_of_eq ?_
      rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      split_ifs with hlt
      · have : x i j = 0 := le_antisymm (not_lt.1 fun h => absurd hlt (not_lt.2 (hex j h)))
          (hx i j).1
        rw [this, zero_mul]
      · rfl
  calc (1 - β) * ρ * (I.optAllocWelfare - I.welfare x)
      = (1 - β) * (ρ * (I.optAllocWelfare - I.welfare x)) := by ring
    _ ≤ (1 - β) * ((ρ - 1) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0)) := mul_le_mul_of_nonneg_left hstep h1β
    _ = (ρ - 1) * ((1 - β) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW hMβ
