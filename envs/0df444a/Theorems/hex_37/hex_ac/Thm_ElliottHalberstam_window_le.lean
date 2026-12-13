-- Prove2me | Theorems.hex_37.hex_ac.Thm_ElliottHalberstam_window_le
-- name    : ElliottHalberstam.window_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:34:03.456938+00:00
-- url     : https://prove2.me/theorems/37ac577d-1619-5d75-8246-278310c01088
-- title:
--   A window of H consecutive values is covered H times by the sums k + l, k, l < 2H
-- statement:
--   For $g : \mathbb{N} \to \mathbb{R}$ with $g \ge 0$ and $H \in \mathbb{N}$,
--   $$H \sum_{t=H}^{2H-1} g(t) \le \sum_{k=0}^{2H-1}\sum_{l=0}^{2H-1} g(k + l).$$
--
--   _Role:_ a counting step in the proof of the dual large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L268-L288

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.window_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (H : ℕ) :
    H * ∑ t ∈ Ico H (2 * H), g t ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) := by sorry
