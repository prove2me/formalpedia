-- Prove2me | Theorems.hex_27.hex_f6.Thm_LaborFisherCE_proposition_2
-- name    : LaborFisherCE.proposition_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:10.563257+00:00
-- url     : https://prove2.me/theorems/27f6f414-f26a-5e73-ad8f-cc25ad0a0ac5
-- title:
--   Proposition 2 — under Assumption 1 equilibrium prices are positive and all budgets and earning requirements clear exactly
-- statement:
--   Let the linear labor market satisfy the standing assumptions and Assumption 1, and let $(p,x,y)$ be a competitive equilibrium. Then $p_\ell>0$ for every task, $\sum_\ell p_\ell x_{i\ell}=B_i$ for every user and $\sum_\ell p_\ell y_{j\ell}=E_j$ for every worker.
--
--   Differences from the source:
--   - encoding: p > 0 → 0 < p ℓ for every ℓ; reason: coordinatewise positivity, the paper's meaning
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Proposition 2, p. 9

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# Proposition 2 — under Assumption 1 equilibrium prices are positive and endowments clear exactly

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Proposition 2, p. 9.

**Formalization Note.** Hypotheses: the standing assumptions (`n, m, k ≥ 1`, `B_i, E_j > 0`,
`Σ B = Σ E`, `v, c ≥ 0`; pp. 8–9) and Assumption 1. `p > 0` is coordinatewise positivity.
-/

namespace LaborFisherCE

open Finset

/-- **Proposition 2** (arXiv:2606.15060v1, p. 9): under Assumption 1 every competitive
equilibrium `(p, x, y)` has `p > 0`, `Σ_ℓ p_ℓ x_iℓ = B_i` for every user and
`Σ_ℓ p_ℓ y_jℓ = E_j` for every worker. -/
theorem proposition_2 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (hCE : M.IsCE p x y) :
    (∀ ℓ, 0 < p ℓ) ∧ (∀ i, ∑ ℓ, p ℓ * x i ℓ = M.B i) ∧ ∀ j, ∑ ℓ, p ℓ * y j ℓ = M.E j := by sorry

end LaborFisherCE
