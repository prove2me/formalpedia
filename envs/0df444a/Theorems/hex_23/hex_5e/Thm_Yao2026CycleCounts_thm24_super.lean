-- Prove2me | Theorems.hex_23.hex_5e.Thm_Yao2026CycleCounts_thm24_super
-- name    : Yao2026CycleCounts.thm24_super
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:03.666361+00:00
-- url     : https://prove2.me/theorems/235e14a2-9273-50cc-8334-88a81650c1a4
-- title:
--   Theorem 2.4(iii): E[C_k] is of order N^(1 - k(1-alpha)) when alpha > alpha_k
-- statement:
--   For k >= 3, c > 0 and 1 - 1/k < alpha < 1, there are constants 0 < C1, C2 with C1 N^(1-k(1-alpha)) <= E[C_k] <= C2 N^(1-k(1-alpha)) for all large N.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Theorem 2.4(iii)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem thm24_super {c α : ℝ} {k : ℕ} (hk : 3 ≤ k) (hc : 0 < c) (hαk : alphaK k < α)
    (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      C₁ * ((n : ℝ) + 1) ^ (1 - (k : ℝ) * (1 - α)) ≤ expCycles (n + 1) c α k ∧
        expCycles (n + 1) c α k ≤ C₂ * ((n : ℝ) + 1) ^ (1 - (k : ℝ) * (1 - α)) := by
  sorry

end Yao2026CycleCounts
