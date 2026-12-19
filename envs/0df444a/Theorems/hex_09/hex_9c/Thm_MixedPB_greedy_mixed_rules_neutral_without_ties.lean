-- Prove2me | Theorems.hex_09.hex_9c.Thm_MixedPB_greedy_mixed_rules_neutral_without_ties
-- name    : MixedPB.greedy_mixed_rules_neutral_without_ties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:51:47.581682+00:00
-- url     : https://prove2.me/theorems/099ce63e-d91b-56c4-b1d2-9da1a3168749
-- title:
--   Mixed rules of Greedy selectors are neutral when there are no ties
-- statement:
--   Let $\mathcal M=[R_1,\dots,R_m]$ be a mixed rule whose stages are all Greedy rules (Definition 4). Each $R_j$ is a deterministic **Greedy selector**: for some variant (standard, or with early stopping), $R_j(J,B,S)$ is a Greedy outcome on every instance $J$, for every budget $B$ and every start set $S$. Such a selector fixes one particular tie-breaking.
--
--   Let $I$ be an instance in which the supporter counts $|N_p|$ are pairwise distinct. Let $I'$ be obtained from $I$ by a relabeling $\sigma$ of the projects, so that $A'_i=\sigma(A_i)$ and $c'(\sigma(p))=c(p)$. Then for all budget lists and all $P_0,P^*$,
--   $$
--   \mathcal M_{I'}\colon\ \sigma(P_0)\ \leadsto\ \sigma(P^*)\qquad\Longleftrightarrow\qquad \mathcal M_{I}\colon\ P_0\ \leadsto\ P^*,
--   $$
--   that is, the mixed execution on $I'$ leads from $\sigma(P_0)$ to $\sigma(P^*)$ exactly when the execution on $I$ leads from $P_0$ to $P^*$.
--
--   Without ties, every Greedy selector is therefore neutral, and so is every mixed rule composed of Greedy stages. The tie-breaking chosen by a selector is irrelevant here, because no ties arise.
--
--   **Formalization Note** Rules are functions `VotingRule n P`. The hypothesis `∀ J B S, IsGreedyOutcome J v B S (R J B S)` says that `R` realizes the Greedy run relation of variant `v` on every instance. The proof combines `greedy_rules_neutral`, `greedy_outcomes_unique_without_ties` and `mixed_run_equivariant_under_relabeling_and_budget_change`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 1 (voting rule), Definition 4 (mixed voting rule), Section 2 (Greedy).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem greedy_mixed_rules_neutral_without_ties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p)
    (hinj : Function.Injective fun p => (supporters I p).card)
    (rules : List (VotingRule n P))
    (hR : ∀ R ∈ rules, ∃ v : GreedyVariant, ∀ J B S, IsGreedyOutcome J v B S (R J B S))
    (budgets : List ℝ) (P₀ Pstar : Finset P) :
    MixedRun I' rules budgets (P₀.map σ.toEmbedding) (Pstar.map σ.toEmbedding) ↔
      MixedRun I rules budgets P₀ Pstar := by sorry

end MixedPB
