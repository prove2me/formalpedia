-- Prove2me | Theorems.hex_16.hex_05.Thm_MixedPB_mes_selects_all_of_rich_voters
-- name    : MixedPB.mes_selects_all_of_rich_voters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:52:37.497553+00:00
-- url     : https://prove2.me/theorems/16052227-c5d2-542a-830b-0bec5614dfc0
-- title:
--   MES selects every project when each voter's budget is at least c(P)
-- statement:
--   If every voter starts with at least the total cost of all projects, the **Method of Equal Shares** selects every project.
--
--   Let $I$ be a participatory budgeting instance with project set $P$, costs $c(p)>0$ and nonempty supporter sets $N_p$. Let $\mu(p)>0$ be a positive satisfaction value for each project, and let MES run from a pre-selected set $P_0$ with initial voter budgets $(b_i)_{i\in N}$ satisfying
--
--   $$
--   b_i\ \ge\ c(P)=\sum_{p\in P}c(p)\qquad\text{for every voter } i .
--   $$
--
--   Then every terminal outcome $P^*$ of MES (under any tie-breaking) satisfies $P^*=P$.
--
--   This is the fact behind the well-definedness of **MES with budget increase** (Section 6.2 and Appendix D). The rule increases the MES budget step by step and stops at the smallest $x^*$ for which the outcome of $\mathrm{MES}_M(x^*)$ is exhaustive or the outcome of $\mathrm{MES}_M(x^*+1)$ is infeasible. Once voter budgets are large enough, MES selects all of $P$. That outcome is either feasible, and then trivially exhaustive, or infeasible. Either way a stopping step must occur.
--
--   **Formalization Note** MES runs are the relation `MESRun` with arbitrary tie-breaking, and outcomes are terminal states (`IsMESOutcome`). The satisfaction function $\mu$ is general; cost satisfaction is the case $\mu=c$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 6.2 (PDF p. 13) and Appendix D (PDF p. 31): MES with budget increase stops at the smallest x* with MES_M(x*) exhaustive or MES_M(x*+1) infeasible

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem mes_selects_all_of_rich_voters {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb : ∀ i, costSet I Finset.univ ≤ b i) (Pstar : Finset P)
    (h : IsMESOutcome I μ P₀ b Pstar) : Pstar = Finset.univ := by sorry

end MixedPB
