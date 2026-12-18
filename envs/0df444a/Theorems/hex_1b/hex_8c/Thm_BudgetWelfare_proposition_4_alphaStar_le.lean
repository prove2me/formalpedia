-- Prove2me | Theorems.hex_1b.hex_8c.Thm_BudgetWelfare_proposition_4_alphaStar_le
-- name    : BudgetWelfare.proposition_4_alphaStar_le
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:40.108094+00:00
-- url     : https://prove2.me/theorems/1b8cb764-dd99-5041-a456-04d35dcfa328
-- title:
--   Proposition 4 — $\alpha^\star(n) \le n/(2\sqrt n - 1)$
-- statement:
--   **Proposition 4.** For every $n \in \mathbb N$ ($n \ge 1$), $\alpha^\star(n) = \max_{\ell \in [n]} \frac{n\ell}{n + \ell(\ell-1)} \le \frac{n}{2\sqrt n - 1}$.
--
--   Differences from the source: none.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 4, p. 11 (PDF p. 12); proof Appendix A.1, p. 26 (PDF p. 27)

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta

namespace BudgetWelfare

/-- **Proposition 4** (arXiv:2602.23027v2, p. 11, PDF p. 12; proof Appendix A.1, PDF p. 27): for
every `n ∈ ℕ`, `α⋆(n) ≤ n / (2√n − 1)`. -/
theorem proposition_4_alphaStar_le (n : ℕ) (hn : 1 ≤ n) :
    alphaStar n ≤ (n : ℝ) / (2 * Real.sqrt n - 1) := by sorry

end BudgetWelfare
