-- Prove2me | Theorems.hex_33.hex_fd.Thm_MixedPB_mes_bought_projects_eligible
-- name    : MixedPB.mes_bought_projects_eligible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:14:04.384801+00:00
-- url     : https://prove2.me/theorems/33fdcd1a-7c33-51f2-b642-e91ed8edffda
-- title:
--   Projects bought by MES are threshold-eligible
-- statement:
--   Every project bought by the MES stage is eligible for the threshold value of the Value-Based method. Consequently its value is at most $v^*$.
--
--   Let $I$ be a participatory-budgeting instance with budget $B$, let $\mu(q)>0$ be satisfaction values, and let $v(q)=|N_q|\mu(q)/c(q)$. Suppose:
--
--   - the MES stage receives pre-selected projects $P_0$, MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - it starts from any nonnegative voter budgets $(b_i)$ with $\sum_i b_i=\alpha B$;
--   - $P^*$ is the outcome of a terminal MES run from these budgets, for any tie-breaking.
--
--   Then every project $q\in P^*\setminus P_0$ satisfies:
--
--   1. $q$ is eligible: $c(U(q))+c(q)\le B_{MES}$, where $U(q)=\{q'\in P_0: v(q')\ge v(q)\}$;
--   2. $v(q)\le v^*$ for the threshold value $v^*$ of the Value-Based method.
--
--   The reason is that MES can only buy a project its supporters can afford, so $c(q)\le\alpha B=B_{MES}-c(P_0)\le B_{MES}-c(U(q))$. This observation is the key to extending Theorem 5 to voter-specific threshold values (Appendix C): every voter supporting a bought project $q$ has $v_i^*\ge v(q)$.
--
--   **Formalization Note** Uses `ThresholdEligible`, `IsThresholdValue` and `upperContour` from `Def_MixedPB_ValueBased`, `IsMESOutcome` from `Def_MixedPB_MES`, and `BudgetProfile` from `Def_MixedPB_Preallocation`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition of the Value-Based method (threshold value v*, eligibility c(U(p))+c(p) <= B_MES), Section 5, and Appendix C (voter-specific thresholds); arXiv 2606.23320v2

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_bought_projects_eligible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (B_MES α : ℝ)
    (pre mesOut : Finset P) (b : Fin n → ℝ)
    (hshare : AvailableShare I B_MES pre α) (hb : BudgetProfile I α b)
    (hmes : IsMESOutcome I μ pre b mesOut) (q : P) (hq : q ∈ mesOut) (hqp : q ∉ pre) :
    ThresholdEligible I μ B_MES pre q ∧
      ∀ vstar, IsThresholdValue I μ B_MES pre vstar → projectValue I μ q ≤ vstar := by sorry

end MixedPB
