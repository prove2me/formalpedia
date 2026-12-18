-- Prove2me | Theorems.hex_45.hex_46.Thm_BudgetWelfare_proposition_10_not_pareto
-- name    : BudgetWelfare.proposition_10_not_pareto
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:32.299994+00:00
-- url     : https://prove2.me/theorems/45469e2a-eb1e-5a4a-9d92-e28400322413
-- title:
--   Proposition 10 — neither GreedyDecomp nor UtilDecomp is Pareto-optimal
-- statement:
--   **Proposition 10.** Neither GreedyDecomp nor UtilDecomp is Pareto-optimal: GreedyDecomp returns a Pareto-dominated allocation on some profile, and so does every mechanism that returns a welfare-optimal decomposable allocation on every profile (every tie-breaking of UtilDecomp).
--
--   Differences from the source:
--   - encoding: UtilDecomp (arbitrary fixed tie-breaking) → every mechanism A with IsUtilDecomp A; reason: the claim holds for every tie-breaking
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 10, p. 39 (PDF p. 40)

import Mathlib
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_d0.hex_22.Def_BudgetWelfare_UtilDecomp
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms

namespace BudgetWelfare

/-- **Proposition 10** (arXiv:2602.23027v2, p. 39, PDF p. 40): neither GreedyDecomp nor
UtilDecomp is Pareto-optimal (for every tie-breaking of UtilDecomp). -/
theorem proposition_10_not_pareto :
    ¬ ParetoOptimalMech greedyDecomp ∧
      ∀ A : Mechanism, IsUtilDecomp A → ¬ ParetoOptimalMech A := by sorry

end BudgetWelfare
