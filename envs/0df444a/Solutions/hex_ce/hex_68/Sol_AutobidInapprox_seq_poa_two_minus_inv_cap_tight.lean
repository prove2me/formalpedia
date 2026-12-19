-- Prove2me | solution 1 for AutobidInapprox.seq_poa_two_minus_inv_cap_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:41:40.080392+00:00
-- url     : https://prove2.me/submissions/1b1fafd7-daf7-4a70-a34a-2c8992e7a185

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_c3.hex_b5.Thm_AutobidInapprox_poa_two_minus_inv_cap_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 1 ∧
      I.optAllocWelfare = 2 - 1 / M := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hw, hopt⟩ := poa_two_minus_inv_cap_tight M hM
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  exact ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, hsw.trans hw, hopt⟩
