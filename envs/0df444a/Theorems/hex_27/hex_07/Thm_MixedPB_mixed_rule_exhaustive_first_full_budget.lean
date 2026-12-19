-- Prove2me | Theorems.hex_27.hex_07.Thm_MixedPB_mixed_rule_exhaustive_first_full_budget
-- name    : MixedPB.mixed_rule_exhaustive_first_full_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:10:57.827828+00:00
-- url     : https://prove2.me/theorems/27075e5a-da04-5224-a3d5-f5a48960fe0f
-- title:
--   Mixed rule with an exhaustive first rule at full budget equals that rule
-- statement:
--   A mixed rule whose first rule is exhaustive and receives the whole budget collapses to that first rule.
--
--   Let $I$ be a participatory budgeting instance with budget $B$, and let $\mathcal R=[R_1,R_2,\dots,R_m]$ be a mixed voting rule (Definition 4) applied with budget schedule $[B,B_2,\dots,B_m]$ and pre-selected set $P_0$. Assume that $R_1$ is an exhaustive voting rule and all $R_k$ are voting rules (Definition 1). Then the outcome $P^*$ of $\mathcal R$ satisfies
--
--   $$
--   P^*=R_1(B,P_0).
--   $$
--
--   Since budget schedules are non-decreasing and bounded by $B$, every later budget equals $B$. The outcome of $R_1$ is exhaustive at $B$, so no later rule can add a project without exceeding $B$. This is the formal content of the remark in Section 6 that, for $R_M=[\mathrm{Greedy},\mathrm{MES}_M,\mathrm{Greedy}]$ evaluated at $[\alpha_{\mathrm G}B,B,B]$, the greedy share $\alpha_{\mathrm G}=1$ corresponds to Greedy. It applies equally to any other exhaustive first rule.
--
--   **Formalization Note** Rules are abstract functions `Instance → ℝ → Finset P → Finset P`. `IsMixedExecution` bundles the budget schedule (positive, at most $B$, non-decreasing), the requirement that every rule is a voting rule, $c(P_0)\le B_1$, and the sequential run.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 6 (PDF p. 12): R_M([alpha_G B, B, B]) with alpha_G = 1 corresponding to Greedy; Definitions 1 and 4

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem mixed_rule_exhaustive_first_full_budget {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (R : VotingRule n P) (rs : List (VotingRule n P)) (bs : List ℝ)
    (P₀ Pstar : Finset P) (hR : IsExhaustiveRule R)
    (hexec : IsMixedExecution I (R :: rs) (I.budget :: bs) P₀ Pstar) :
    Pstar = R I I.budget P₀ := by sorry

end MixedPB
