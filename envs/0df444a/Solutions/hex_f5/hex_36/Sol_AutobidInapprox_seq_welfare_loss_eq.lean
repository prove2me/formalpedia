-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:15:52.675829+00:00
-- url     : https://prove2.me/submissions/2f294a62-fe5e-42b5-a988-b3ec22a381d6

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (T : ℕ) (hT : 1 ≤ T) (x : ℕ → N → S → ℝ)
    (hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t)) :
    I.optAllocWelfare - I.seqWelfare T x =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i,
        x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ j, ∑ i, x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        - I.val i j) = I.optAllocWelfare - I.welfare (x t) :=
    fun t ht => (welfare_loss_eq I (x t) (hx t ht)).symm
  rw [Finset.sum_congr rfl hround, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hW : I.seqWelfare T x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.welfare (x t) := rfl
  rw [hW]
  field_simp
