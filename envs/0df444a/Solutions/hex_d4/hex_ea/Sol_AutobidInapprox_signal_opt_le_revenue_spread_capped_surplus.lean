-- Prove2me | solution 1 for AutobidInapprox.signal_opt_le_revenue_spread_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:31.654553+00:00
-- url     : https://prove2.me/submissions/c5c9e7ca-99b0-4763-ba1e-d3fd7b1fdddf

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
import Theorems.hex_73.hex_41.Thm_AutobidInapprox_signal_poa_spread_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (κ - γ) * I.optAllocWelfare ≤
      (2 * κ - 1 - γ * κ) * I.revenue m x + κ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have h1 := signal_poa_spread_capped_surplus I hv γ hγ1 hsig m x heq hfull κ hκ
  have hbind := heq.2.2.2.2.2
  have hRW : I.welfare x - I.revenue m x = ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    unfold Instance.welfare Instance.revenue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hmi
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hbind i hmi, sub_self]
  have hW : I.welfare x = I.revenue m x + ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hW] at h1
  linarith
