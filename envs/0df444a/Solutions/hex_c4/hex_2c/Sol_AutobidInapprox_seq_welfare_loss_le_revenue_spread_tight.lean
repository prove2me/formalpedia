-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_revenue_spread_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:28:44.794335+00:00
-- url     : https://prove2.me/submissions/685e8a14-0309-4162-838a-bc23f561c66b

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_a0.hex_f6.Thm_AutobidInapprox_welfare_loss_le_revenue_spread_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ ∧
      κ * (I.optAllocWelfare - I.seqWelfare T x) = (κ - 1) * I.seqRevenue T m x := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hsp, hw, hr, hopt⟩ := welfare_loss_le_revenue_spread_tight M κ hκ1 hκM
  obtain ⟨hseq, hsr, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  have hκ0 : κ ≠ 0 := by linarith
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, fun _ _ => hsp, hsw.trans hw,
    hsr.trans hr, hopt, ?_⟩
  rw [hopt, hsw, hw, hsr, hr]
  field_simp
  ring
