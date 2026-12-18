-- Prove2me | Theorems.hex_47.hex_5a.Thm_BudgetWelfare_lemma_1_util_saturation
-- name    : BudgetWelfare.lemma_1_util_saturation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:21.271378+00:00
-- url     : https://prove2.me/theorems/475ab777-dfa7-505e-94a0-3394c1c3a36c
-- title:
--   Lemma 1 — Util saturates every ceiling: $\sqcap(a^U,\mu^k) = \min(1, \sum_j \mu^k_j)$
-- statement:
--   **Lemma 1.** For every profile $P \in \mathcal P_{n,m}$ ($n \ge 1$, $m \ge 2$), the aggregate $a^U$ returned by Util satisfies, for every $k \in [n]$,
--   $$\sqcap(a^U, \mu^k) = \min\Big(1, \sum_{j \in [m]} \mu^k_j\Big).$$
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Lemma 1, p. 13 (PDF p. 14)

import Mathlib
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Lemma 1** (arXiv:2602.23027v2, p. 13, PDF p. 14): for any instance, Util returns an
aggregate `a^U` with `⊓(a^U, μ^k) = min(1, Σ_{j ∈ [m]} μ^k_j)` for every `k ∈ [n]`. -/
theorem lemma_1_util_saturation (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    overlap (util P) (fun j => mu P k j) = min 1 (∑ j, mu P k j) := by sorry

end BudgetWelfare
