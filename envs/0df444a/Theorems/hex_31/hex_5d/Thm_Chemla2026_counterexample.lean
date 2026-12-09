-- Prove2me | Theorems.hex_31.hex_5d.Thm_Chemla2026_counterexample
-- name    : Chemla2026.counterexample
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:56:38.886252+00:00
-- url     : https://prove2.me/theorems/315d2f24-7b02-5260-a355-1510bd0df2e8
-- title:
--   The discrete frontier is not O(eta + eps): an explicit family
-- statement:
--   With J = k, eta = eps = 1/k, the grid frontier lies between 2 sqrt(2/k) - 4/k and 2 sqrt(2/k), so its ratio to eta + eps = 2/k is between sqrt(2k) - 2 and sqrt(2k); in particular no constant C gives F_{1/k}(1/k) <= C (eta + eps) for all k.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Section 2, after Theorem 2.2

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem counterexample :
    (∀ k : ℕ, 2 ≤ k →
      2 * Real.sqrt (2 / k) - 4 / k ≤ gridFrontier k (1 / k) (1 / k) ∧
      gridFrontier k (1 / k) (1 / k) ≤ 2 * Real.sqrt (2 / k) ∧
      Real.sqrt (2 * k) - 2 ≤ gridFrontier k (1 / k) (1 / k) / (2 / k) ∧
      gridFrontier k (1 / k) (1 / k) / (2 / k) ≤ Real.sqrt (2 * k)) ∧
    ¬ ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → gridFrontier k (1 / k) (1 / k) ≤ C * (1 / k + 1 / k) := by sorry

end Chemla2026
