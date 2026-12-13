-- Prove2me | Theorems.hex_42.hex_7d.Thm_Lyu2026GHZDepth_thm1_only_if
-- name    : Lyu2026GHZDepth.thm1_only_if
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:12.978118+00:00
-- url     : https://prove2.me/theorems/427dfcb9-a3f0-59ab-8cff-41267ce884a7
-- title:
--   Theorem 1, only-if half: k-producible implies x <= x*_k(N)
-- statement:
--   For k < N, if rho(x) is k-producible then x <= x*_k(N).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Theorem 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem thm1_only_if {N k : ℕ} (hk : k < N) {x : ℝ} (h : IsKProducible k (rhoWN N x)) :
    x ≤ xstar N k := by
  sorry

end Lyu2026GHZDepth
