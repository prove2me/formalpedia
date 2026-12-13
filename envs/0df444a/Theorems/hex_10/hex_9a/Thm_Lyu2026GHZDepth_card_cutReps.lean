-- Prove2me | Theorems.hex_10.hex_9a.Thm_Lyu2026GHZDepth_card_cutReps
-- name    : Lyu2026GHZDepth.card_cutReps
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:04.954957+00:00
-- url     : https://prove2.me/theorems/109afcc9-2b0f-5ad8-b51a-46f6427b3d7f
-- title:
--   There are 2^(N-1) - 1 cuts
-- statement:
--   For N >= 1 the number of cut representatives is 2^(N-1) - 1.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Eq. (2), the set A

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem card_cutReps {N : ℕ} (hN : 1 ≤ N) : (cutReps N).card = 2 ^ (N - 1) - 1 := by
  sorry

end Lyu2026GHZDepth
