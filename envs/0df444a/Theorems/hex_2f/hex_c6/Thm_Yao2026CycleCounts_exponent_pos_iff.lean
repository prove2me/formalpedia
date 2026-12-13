-- Prove2me | Theorems.hex_2f.hex_c6.Thm_Yao2026CycleCounts_exponent_pos_iff
-- name    : Yao2026CycleCounts.exponent_pos_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:23.650045+00:00
-- url     : https://prove2.me/theorems/2fc6c848-41f7-5c35-8e98-8f35d1a34377
-- title:
--   The exponent 1 - k(1-alpha) is positive iff alpha > alpha_k
-- statement:
--   For k >= 1, 0 < 1 - k(1-alpha) exactly when 1 - 1/k < alpha.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Theorem 2.4(iii)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem exponent_pos_iff {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    0 < 1 - (k : ℝ) * (1 - α) ↔ alphaK k < α := by
  sorry

end Yao2026CycleCounts
