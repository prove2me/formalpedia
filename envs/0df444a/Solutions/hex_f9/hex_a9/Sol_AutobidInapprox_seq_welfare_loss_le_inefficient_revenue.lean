-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:00:53.352281+00:00
-- url     : https://prove2.me/submissions/5ee11893-7690-4d3d-bcd1-ba638b8846d2

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f5.hex_36.Thm_AutobidInapprox_seq_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) := by
  have hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t) := fun t ht =>
    ⟨(hauc t ht).2.1, (hauc t ht).2.2.2⟩
  rw [seq_welfare_loss_eq I T hT x hx]
  have hTpos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hTpos
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hm := (hauc t ht).1
  have hxt := (hauc t ht).2.1
  set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
  have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
  split_ifs with hlt
  · obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
    have hne : i' ≠ i := by
      rintro rfl; rw [← hvb] at hi'; rw [hi'] at hlt; exact lt_irrefl _ hlt
    have hbid : I.bid (m t) i' j ≤ I.highestOther (m t) i j :=
      (Finset.le_fold_max (I.bid (m t) i' j)).2
        (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
    have hvi' : vb ≤ I.bid (m t) i' j := by
      rw [← hvb] at hi'; rw [hi']; unfold Instance.bid
      nlinarith [(hm i').1, hv i' j]
    exact mul_le_mul_of_nonneg_left (by linarith [hv i j]) (hxt i j).1
  · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
    rw [this, sub_self, mul_zero]
