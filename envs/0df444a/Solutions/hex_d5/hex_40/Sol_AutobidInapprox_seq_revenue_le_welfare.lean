-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:56.129301+00:00
-- url     : https://prove2.me/submissions/680b0028-acca-48a5-aa99-c1db98b33162

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T β m x) :
    I.seqRevenue T m x ≤ I.seqWelfare T x + Fintype.card N * β := by
  obtain ⟨-, -, hros⟩ := h
  set A : N → ℝ := fun i => ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j with hA
  set B : N → ℝ := fun i => ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j with hB
  have hi : ∀ i, (1 / (T : ℝ)) * B i ≤ (1 / (T : ℝ)) * A i + β := fun i => by
    have := hros i; simp only [hA, hB]; linarith
  have hsum : ∑ i, (1 / (T : ℝ)) * B i ≤ ∑ i, ((1 / (T : ℝ)) * A i + β) :=
    Finset.sum_le_sum fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrev : I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ i, B i := by
    unfold Instance.seqRevenue; simp only [hB]; rw [Finset.sum_comm]
  have hwel : I.seqWelfare T x = (1 / (T : ℝ)) * ∑ i, A i := by
    unfold Instance.seqWelfare; simp only [hA]; rw [Finset.sum_comm]
  rw [hrev, hwel]; linarith
