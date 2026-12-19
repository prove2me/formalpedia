-- Prove2me | solution 1 for AutobidInapprox.gap_forces_high_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:09:31.224513+00:00
-- url     : https://prove2.me/submissions/962fc325-729b-4645-a1d0-3acb06de48e4

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_71.hex_98.Thm_AutobidInapprox_welfare_loss_le_revenue

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ)
    (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    (1 - ε) * I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  obtain ⟨h1, h2⟩ := welfare_loss_le_revenue I hv hNR m x heq
  exact ⟨by linarith, h2⟩
