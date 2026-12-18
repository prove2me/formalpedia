-- Prove2me | Theorems.hex_2a.hex_11.Thm_BudgetWelfare_proposition_14_pu_ratio
-- name    : BudgetWelfare.proposition_14_pu_ratio
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:07.021939+00:00
-- url     : https://prove2.me/theorems/2a1168e7-d516-50b4-beaa-b4eb36e57af4
-- title:
--   Proposition 14 — PiecewiseUniform has welfare ratio exactly $(n+1)/3$ on some profile
-- statement:
--   **Proposition 14.** For every even $n \ge 4$ there are instances with $n$ voters in which, if $a$ is the outcome of PiecewiseUniform, $\frac{n+1}{3}\, w(a) = w(a^{Opt})$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 14, p. 45 (PDF p. 46)

import Mathlib
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Proposition 14** (arXiv:2602.23027v2, p. 45, PDF p. 46): for every `n ∈ ℕ` with `n ≥ 4`
even, there are instances with `n` voters in which, if `a` is the outcome of PiecewiseUniform,
`(n + 1)/3 · w(a) = w(a^Opt)`. -/
theorem proposition_14_pu_ratio (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Profile n m, ∃ aOpt : Fin m → ℝ, IsWelfareOptimal P aOpt ∧
      ((n : ℝ) + 1) / 3 * welfare P (piecewiseUniform P) = welfare P aOpt := by sorry

end BudgetWelfare
