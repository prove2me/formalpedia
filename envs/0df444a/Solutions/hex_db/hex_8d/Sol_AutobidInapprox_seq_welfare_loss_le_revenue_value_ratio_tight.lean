-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_revenue_value_ratio_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:55:18.568431+00:00
-- url     : https://prove2.me/submissions/46a91b07-78be-4720-8d74-d7ef2608130e

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f3.hex_66.Thm_AutobidInapprox_welfare_loss_le_revenue_value_ratio_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.seqWelfare T x) = (ρ - 1) * I.seqRevenue T m x := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hvr, hw, hr, hopt, hloss⟩ :=
    welfare_loss_le_revenue_value_ratio_tight M ρ hρ1 hρM
  obtain ⟨hseq, hsr, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  exact ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, hvr, hsw.trans hw, hsr.trans hr, hopt,
    by rw [hsw, hsr]; exact hloss⟩
