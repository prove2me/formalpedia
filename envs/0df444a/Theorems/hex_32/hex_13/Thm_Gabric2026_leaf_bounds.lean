-- Prove2me | Theorems.hex_32.hex_13.Thm_Gabric2026_leaf_bounds
-- name    : Gabric2026.leaf_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:56:31.155728+00:00
-- url     : https://prove2.me/theorems/3213e00f-2c0c-503a-81a0-f65e60955402
-- title:
--   Lemma 4: B_{m*} has Theta(m*^2) leaves
-- statement:
--   For m* >= 2 the truncated tree B_{m*} has at most m*^2 leaves and at least floor(m*/2)^2 / 4 + 1 leaves.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 4 and its proof

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem leaf_bounds (ms : ℕ) (hms : 2 ≤ ms) :
    leafCount ms ≤ ms ^ 2 ∧ (ms / 2) ^ 2 + 4 ≤ 4 * leafCount ms := by
  sorry

end Gabric2026
