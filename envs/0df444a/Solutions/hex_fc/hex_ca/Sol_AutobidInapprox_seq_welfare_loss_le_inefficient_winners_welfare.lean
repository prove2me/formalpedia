-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_winners_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:11:04.114275+00:00
-- url     : https://prove2.me/submissions/45cddd72-3ba5-4e22-aa27-7ec2420f669f

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f9.hex_a9.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_revenue

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  refine (seq_welfare_loss_le_inefficient_revenue I hv T hT m x hauc).trans ?_
  have hTpos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  have hp0 : ∀ t i j, 0 ≤ I.highestOther (m t) i j := fun t i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hex
  · have h1 : ∑ t ∈ Finset.Icc 1 T, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
      refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ((hauc t ht).2.1 i j).1 (hp0 t i j)
    have := hros i
    nlinarith [mul_le_mul_of_nonneg_left h1 hTpos]
  · push Not at hex
    refine le_of_eq ?_
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    split_ifs with hlt
    · have : x t i j = 0 := le_antisymm
        (not_lt.1 fun h => absurd hlt (not_lt.2 (hex t ht j h))) ((hauc t ht).2.1 i j).1
      rw [this, zero_mul]
    · rfl
