-- Prove2me | Theorems.hex_28.hex_45.Thm_MixedPB_mes_not_alpha_efficient_all_voters_approve
-- name    : MixedPB.mes_not_alpha_efficient_all_voters_approve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:19:59.031204+00:00
-- url     : https://prove2.me/theorems/2845f532-8b6a-5050-97a8-63ffa05a8bc8
-- title:
--   MES is not α-efficient, even when every voter approves a project
-- statement:
--   This is a non-degenerate version of the fact that MES is not $\alpha$-efficient: it holds even when every voter approves at least one project, and for every $\alpha>0$.
--
--   For every $\alpha>0$, there is an instance $I=(B,P,A,c)$ with the following properties.
--   1. Every voter approves at least one project ($A_i\neq\emptyset$ for all $i$).
--   2. MES with cost satisfaction, started from $P_0=\emptyset$ with equal budgets $B/n$, has at least one outcome.
--   3. No MES outcome $Q$ is efficient up to one project (Definition 2) with respect to budget $\alpha B$: some outcome of cost at most $\alpha B$ has strictly larger utilitarian welfare than $Q$, and than $Q\cup\{p\}$ for every single project $p\notin Q$.
--
--   Welfare is measured as $W(S)=\sum_i c(S\cap A_i)$. Proportional spending protects small groups, but here it leaves a large welfare gain unclaimed. A lone voter's expensive projects are never affordable from an equal share, while a group's cheap project is. This contrasts with Proposition 2, under which Greedy is $\alpha$-efficient.
--
--   **Formalization Note** The witness has $k+1$ voters with $k=\lceil5/\alpha\rceil+1$, budget $k+1$, two projects $g_0,g_1$ of cost $2$ approved by voter $0$ only, and one project $h$ of cost $1/k$ approved by all other voters. The unique MES outcome is $\{h\}$, of welfare $1$, while $\{g_0,g_1,h\}$ costs $4+1/k\le\alpha B$ and has welfare $5$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 2 (efficiency up to one project) and Proposition 2 (contrast with Greedy); MES as in Section 2.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_not_alpha_efficient_all_voters_approve (α : ℝ) (hα0 : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ i, (I.approvals i).Nonempty) ∧
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      ∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by sorry

end MixedPB
