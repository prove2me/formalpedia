-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_overbidders_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:34:25.360379+00:00
-- url     : https://prove2.me/submissions/e27d38eb-faef-4546-aa4f-d713a4250545

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_6b.hex_05.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_welfare
import Theorems.hex_91.hex_03.Thm_AutobidInapprox_inefficient_winner_overbids

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) := by
  have hW := welfare_loss_le_inefficient_winners_welfare I hv hNR m x heq
  have hO := (inefficient_winner_overbids I hv m x heq).2
  have hx := heq.2.1
  refine hW.trans (Finset.sum_le_sum fun i _ => ?_)
  have hwel : 0 ≤ ∑ j, x i j * I.val i j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hx i j).1 (hv i j)
  split_ifs with hex hm hm
  · exact le_rfl
  · exfalso; obtain ⟨j, hpos, hlt⟩ := hex; exact hm (hO i j hpos hlt).2
  · exact hwel
  · exact le_rfl
