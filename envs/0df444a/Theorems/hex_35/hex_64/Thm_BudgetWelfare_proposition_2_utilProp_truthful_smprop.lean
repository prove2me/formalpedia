-- Prove2me | Theorems.hex_35.hex_64.Thm_BudgetWelfare_proposition_2_utilProp_truthful_smprop
-- name    : BudgetWelfare.proposition_2_utilProp_truthful_smprop
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:29.829487+00:00
-- url     : https://prove2.me/theorems/356441f6-8f76-54d6-818b-a5c63ca25162
-- title:
--   Proposition 2 — UtilProp is truthful and single-minded proportional
-- statement:
--   **Proposition 2.** UtilProp is truthful and single-minded proportional.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 2, p. 8 (PDF p. 9)

import Mathlib
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional

namespace BudgetWelfare

/-- **Proposition 2** (arXiv:2602.23027v2, p. 8, PDF p. 9): UtilProp is truthful and single-minded
proportional. -/
theorem proposition_2_utilProp_truthful_smprop :
    Truthful utilProp ∧ SMProportional utilProp := by sorry

end BudgetWelfare
