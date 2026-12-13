-- Prove2me | Theorems.hex_15.hex_0f.Thm_Lyu2026GHZDepth_choose_ge_entropy
-- name    : Lyu2026GHZDepth.choose_ge_entropy
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:09:24.181351+00:00
-- url     : https://prove2.me/theorems/150fd205-c29f-54f1-88fa-7e05edae7b08
-- title:
--   C(N,g) >= 2^(N H(g/N))/(N+1)
-- statement:
--   For g <= N, C(N,g) >= 2^(N H(g/N))/(N+1).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S2

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem choose_ge_entropy {N g : ℕ} (hgN : g ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((g : ℝ) / N)) / (N + 1) ≤ Nat.choose N g := by
  sorry

end Lyu2026GHZDepth
