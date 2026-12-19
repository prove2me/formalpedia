-- Prove2me | Theorems.hex_3d.hex_9b.Thm_MixedPB_large_tie_greedy_outcome_exists_unique
-- name    : MixedPB.large_tie_greedy_outcome_exists_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:47:06.247353+00:00
-- url     : https://prove2.me/theorems/3d9b9586-992d-5767-8803-3e375435af7e
-- title:
--   Greedy with large-project tie-breaking has a unique outcome
-- statement:
--   Theorem 4 uses Greedy "with tie-breaking in favor of large projects". At each step this rule adds, among the affordable projects of maximum support, one of maximum cost. This theorem shows that the tie-breaking rule makes Greedy deterministic, except for projects that agree in both support and cost.
--
--   Let $I$ be an instance in which no two distinct projects have both the same number of supporters and the same cost, that is, $p\mapsto(|N_p|,c(p))$ is injective. Then for every rule budget $B_G$ and pre-selected set $P_0$ there is **exactly one** set $P^*$ such that
--
--   1. $P^*$ is an outcome of Greedy with tie-breaking in favor of large projects, started from $P_0$ with budget $B_G$, and
--   2. $P^*$ is an outcome of standard Greedy started from $P_0$ with budget $B_G$.
--
--   In particular, the instances used for Theorem 4 have a well-defined Greedy outcome under this tie-breaking whenever equally supported projects have distinct costs.
--
--   **Formalization Note** The large-project rule is the run relation `IsLargeTieGreedyOutcome`, whose steps choose a project satisfying `LargeProjectTie`. Standard Greedy is `IsGreedyOutcome I .standard`. Existence, and the fact that every large-tie outcome is a standard Greedy outcome, are imported from `large_tie_greedy_outcome_exists`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 4 (Greedy with tie-breaking in favor of large projects) and Appendix B, Proposition 7.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem large_tie_greedy_outcome_exists_unique {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (hinj : Function.Injective fun p => ((supporters I p).card, I.cost p))
    (B_G : ℝ) (P₀ : Finset P) :
    ∃! Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar ∧ IsGreedyOutcome I .standard B_G P₀ Pstar := by sorry

end MixedPB
