-- Prove2me | Theorems.hex_01.hex_6e.Thm_HlibiciucLeahu2026_theorem_4_3_cdfs
-- name    : HlibiciucLeahu2026.theorem_4_3_cdfs
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:05:07.823283+00:00
-- url     : https://prove2.me/theorems/016eafdf-1ea6-5841-8654-8e4d45668c9e
-- title:
--   Theorem 4.3 converse: sign selectors give solutions
-- statement:
--   Every sign selector σ satisfying (4.14) gives cdfs M ± σ|A| satisfying (4.1).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.3, (4.15)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_3_cdfs (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (hadm : Admissible FW FZ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = 1 ∨ σ t = -1)
    (hinc : ∀ s t, s < t → |branch FW FZ σ t - branch FW FZ σ s| ≤ midM FW FZ t - midM FW FZ s) :
    IsCDF (fun t => midM FW FZ t + branch FW FZ σ t) ∧
      IsCDF (fun t => midM FW FZ t - branch FW FZ σ t) ∧
      IndepExtrema (fun t => midM FW FZ t + branch FW FZ σ t)
        (fun t => midM FW FZ t - branch FW FZ σ t) FW FZ := by
  sorry

end HlibiciucLeahu2026
