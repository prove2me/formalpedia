-- Prove2me | Theorems.hex_3b.hex_db.Thm_ExactEmbezzlement_corollary_4_16
-- name    : ExactEmbezzlement.corollary_4_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:49.017487+00:00
-- url     : https://prove2.me/theorems/3bdb0b90-43d8-593d-8555-236588d5c03d
-- title:
--   Corollary 4.16 — countably infinitely many algebraic $\lambda$ outside every $\Lambda_d$
-- statement:
--   The set of algebraic numbers $\lambda\in(0,1)$ with $\lambda\notin\bigcup_{d\ge2}\Lambda_d$, i.e. for which the AFD factor of type $\mathrm{III}_\lambda$ is not a minimal embezzling factor, is countably infinite.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 4.16, p. 29 (PDF page 29)

import Mathlib
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

namespace ExactEmbezzlement

/-- Corollary 4.16 (arXiv:2605.22713v2, p. 29): the algebraic numbers `λ ∈ (0, 1)` lying in no
`Λ_d` (`d ≥ 2`), i.e. for which the AFD type `III_λ` factor is not a minimal embezzling factor, form
a countably infinite set. -/
theorem corollary_4_16 :
    ({lam : ℝ | lam ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAlgebraic ℚ lam ∧ ∀ d, 2 ≤ d → lam ∉ Lambda d}).Countable ∧
    ({lam : ℝ | lam ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAlgebraic ℚ lam ∧ ∀ d, 2 ≤ d → lam ∉ Lambda d}).Infinite := by sorry

end ExactEmbezzlement
