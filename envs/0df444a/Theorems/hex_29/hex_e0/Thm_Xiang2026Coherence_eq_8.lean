-- Prove2me | Theorems.hex_29.hex_e0.Thm_Xiang2026Coherence_eq_8
-- name    : Xiang2026Coherence.eq_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:00:09.944498+00:00
-- url     : https://prove2.me/theorems/29e06e78-a0bc-5b24-802f-139782d2d7f0
-- title:
--   Eq. (8): the witness as one half |(E - O) - Σ (-1)^{|a|} p(a)^2|
-- statement:
--   For a distribution summing to 1, C_n = (1/2)|(Σ_a (-1)^{|a|} p(a))^2 - Σ_a (-1)^{|a|} p(a)^2|.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Eq. (8)

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem eq_8 (n : ℕ) (p : Outcome n → ℝ) (hp : ∑ a, p a = 1) :
    C n p = (1 / 2) * |∑ a, (-1 : ℝ) ^ weight a * p a - ∑ a, (-1 : ℝ) ^ weight a * p a ^ 2| := by
  sorry

end Xiang2026Coherence
