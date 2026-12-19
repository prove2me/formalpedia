-- Prove2me | solution 1 for AutobidInapprox.responsive_poa_two_minus_inv_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:50:31.351397+00:00
-- url     : https://prove2.me/submissions/b56c7efd-2403-431b-a38f-967e828e37de

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_3b.hex_dd.Thm_AutobidInapprox_seq_poa_two_minus_inv_cap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) * (Fintype.card N : ℝ) * β :=
  seq_poa_two_minus_inv_cap I hv T β m x h.1
