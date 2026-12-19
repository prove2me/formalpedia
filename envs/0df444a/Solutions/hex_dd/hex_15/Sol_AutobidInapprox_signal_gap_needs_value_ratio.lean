-- Prove2me | solution 1 for AutobidInapprox.signal_gap_needs_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:31.448834+00:00
-- url     : https://prove2.me/submissions/25dd9e33-7a7d-4440-8f38-0d0970219721

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
import Theorems.hex_ed.hex_d1.Thm_AutobidInapprox_signal_poa_value_ratio

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1)
    (hgap : 2 * I.welfare x < (1 + γ) * I.optAllocWelfare) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < γ * I.val i' j := by
  by_contra hcon
  push Not at hcon
  have hρ1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ0, one_mul]; exact hγ1.le
  have hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ (1 / γ) * I.val i j := by
    intro i i' j hpos
    have h := hcon i i' j hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hγ0]
    linarith
  have key := signal_poa_value_ratio I hv γ hγ0.le hγ1.le hsig m x heq hfull (1 / γ) hρ1 hρ
  have := mul_le_mul_of_nonneg_left key hγ0.le
  have e1 : γ * ((1 / γ - γ) * I.optAllocWelfare) = (1 - γ) * ((1 + γ) * I.optAllocWelfare) := by
    field_simp; ring
  have e2 : γ * ((2 * (1 / γ) - 1 - γ * (1 / γ)) * I.welfare x) = (1 - γ) * (2 * I.welfare x) := by
    field_simp; ring
  rw [e1, e2] at this
  have h1g : 0 < 1 - γ := by linarith
  have := le_of_mul_le_mul_left this h1g
  linarith
