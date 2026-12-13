-- Prove2me | Theorems.hex_29.hex_23.Thm_Yao2026CycleCounts_abs_pow_sub_pow_le_max
-- name    : Yao2026CycleCounts.abs_pow_sub_pow_le_max
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:49.838459+00:00
-- url     : https://prove2.me/theorems/29236d39-5bca-520a-a9ce-7bf94237ea8e
-- title:
--   |x^k - y^k| <= k |x - y| max(|x|,|y|)^(k-1)
-- statement:
--   For real x, y and natural k, |x^k - y^k| <= k |x-y| max(|x|,|y|)^(k-1).
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, proof of Theorem 2.4(i)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem abs_pow_sub_pow_le_max (x y : ℝ) (k : ℕ) :
    |x ^ k - y ^ k| ≤ k * |x - y| * max |x| |y| ^ (k - 1) := by
  sorry

end Yao2026CycleCounts
