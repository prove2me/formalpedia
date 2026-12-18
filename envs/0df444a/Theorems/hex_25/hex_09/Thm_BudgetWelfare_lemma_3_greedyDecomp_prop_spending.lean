-- Prove2me | Theorems.hex_25.hex_09.Thm_BudgetWelfare_lemma_3_greedyDecomp_prop_spending
-- name    : BudgetWelfare.lemma_3_greedyDecomp_prop_spending
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:15.18535+00:00
-- url     : https://prove2.me/theorems/250964be-54a5-5e0d-947c-2ba959e17d23
-- title:
--   Lemma 3 — GreedyDecomp satisfies proportional spending
-- statement:
--   **Lemma 3.** GreedyDecomp satisfies proportional spending.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Lemma 3, p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending

namespace BudgetWelfare

/-- **Lemma 3** (arXiv:2602.23027v2, p. 15, PDF p. 16): GreedyDecomp satisfies proportional
spending. -/
theorem lemma_3_greedyDecomp_prop_spending : PropSpending greedyDecomp := by sorry

end BudgetWelfare
