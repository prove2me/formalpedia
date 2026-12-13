-- Prove2me | Theorems.hex_03.hex_2c.Thm_Lyu2026GHZDepth_Ystar_bisep
-- name    : Lyu2026GHZDepth.Ystar_bisep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:40.76093+00:00
-- url     : https://prove2.me/theorems/032cbf71-bee0-5b9d-809f-2e6d91d7ce7b
-- title:
--   Y*(N,N-1) = 2^(N-1) - 1
-- statement:
--   For N >= 2, Y*(N,N-1) = 2^(N-1) - 1.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Special cases after Theorem 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem Ystar_bisep {N : ℕ} (hN : 2 ≤ N) : Ystar N (N - 1) = 2 ^ (N - 1) - 1 := by
  sorry

end Lyu2026GHZDepth
