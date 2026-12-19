-- Prove2me | solution 1 for AutobidInapprox.responsive_poa_safe_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:34:29.857951+00:00
-- url     : https://prove2.me/submissions/86fc43d8-9328-4200-8019-cfced78d9de7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ed.hex_e1.Thm_AutobidInapprox_seq_poa_multiplier_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (L : ℝ) (hL : 0 < L)
    (hfloor : ∀ i, L ≤ I.msafe μ i) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - L) * I.seqWelfare T x + (I.M - L) * (Fintype.card N : ℝ) * β := by
  obtain ⟨hseq, hsafe, -⟩ := h
  have hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ (I.M / L) * m t i' := by
    intro t ht i i'
    obtain ⟨hm, -⟩ := hseq.2.1 t ht
    have h1 : L ≤ m t i' := le_trans (hfloor i') (hsafe i' t ht)
    have hM0 : 0 ≤ I.M := le_trans zero_le_one (le_trans (hm i).1 (hm i).2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [(hm i).2, (hm i).1]
  have key := seq_poa_multiplier_spread I hv T β m x hseq (I.M / L) hκ
  have e1 : L * ((I.M / L) * I.optAllocWelfare) = I.M * I.optAllocWelfare := by
    field_simp
  have e2 : L * ((2 * (I.M / L) - 1) * I.seqWelfare T x
      + (I.M / L - 1) * (Fintype.card N : ℝ) * β)
      = (2 * I.M - L) * I.seqWelfare T x + (I.M - L) * (Fintype.card N : ℝ) * β := by
    field_simp
  rw [← e1, ← e2]
  exact mul_le_mul_of_nonneg_left key hL.le
