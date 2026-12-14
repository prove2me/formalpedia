-- Prove2me | solution 1 for BootRobust.Perf.inf_Cj_ge
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:47.042459+00:00
-- url     : https://prove2.me/submissions/f9a1881f-3823-4df2-b3a7-1563072553ce

import Mathlib
import Definitions.hex_28.hex_36.Def_BootRobust_Perf_Setting

open BootRobust.Perf

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ → Finset ι) (hNmono : Monotone N) (hN0 : N 0 = ∅)
    (hNn : N n = Finset.univ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (Dtr : ι → ℝ)
    (hDtr : Dtr ∈ stdSimplex ℝ ι) (hDtrpos : ∀ i, 0 < Dtr i) (r : ℝ) (ℓ : ι → ℝ) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 n) :
    max (r : EReal) (rj n k N Dtr j) ≤
      ⨅ D ∈ Cj n k N w ℓ (robustBudget n k N w ℓ Dtr r) j, bootDist D Dtr := by
  refine le_iInf fun D => le_iInf fun hD => max_le ?_ ?_
  · apply le_of_not_gt
    intro hlt
    apply not_le_of_gt hD.2
    calc
      partialEst n k N w ℓ j D ≤ partialRobust n k N w ℓ Dtr r j := by
        unfold partialRobust
        exact le_iSup₂_of_le D ⟨hD.1.1, hlt.le⟩ le_rfl
      _ ≤ robustBudget n k N w ℓ Dtr r := by
        unfold robustBudget
        exact le_iSup₂_of_le j hj le_rfl
  · unfold rj
    exact iInf₂_le D hD.1
