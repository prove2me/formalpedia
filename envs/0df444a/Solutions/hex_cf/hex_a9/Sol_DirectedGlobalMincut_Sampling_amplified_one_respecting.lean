-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.amplified_one_respecting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:31:24.898044+00:00
-- url     : https://prove2.me/submissions/15233c7a-3f3e-4df4-b243-0d9e22725da9

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_8c.hex_6c.Thm_DirectedGlobalMincut_Sampling_one_respecting_distribution
import Theorems.hex_03.hex_83.Thm_DirectedGlobalMincut_Sampling_repetition_amplification

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤ (1 / 2) ^ R := by
  obtain ⟨μ, h1, h2⟩ := one_respecting_distribution G r w k hk hcut L hL0 hLk t ht
  refine ⟨μ, h1, fun S hS hw => ?_⟩
  have h := h2 S hS hw
  have := repetition_amplification μ (fun T => OneRespects G T S) (by convert h using 3) R
  convert this using 3
