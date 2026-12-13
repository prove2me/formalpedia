-- Prove2me | Theorems.hex_48.hex_51.Thm_Xiang2026Coherence_parity_sum
-- name    : Xiang2026Coherence.parity_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:59:45.543342+00:00
-- url     : https://prove2.me/theorems/4851c7be-7703-52a5-8310-ffc8fd2eb5cc
-- title:
--   Eq. (5): the parity-signed sum of a product factorises
-- statement:
--   Σ_a (-1)^{|a|} ∏_i u_i(a_i) = ∏_i (u_i(0) - u_i(1)).
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Eq. (5)

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem parity_sum (n : ℕ) (x : Fin n → ℝ) :
    ∑ a : Outcome n, (-1 : ℝ) ^ weight a * prodDist x a = ∏ i, (2 * x i - 1) := by
  sorry

end Xiang2026Coherence
