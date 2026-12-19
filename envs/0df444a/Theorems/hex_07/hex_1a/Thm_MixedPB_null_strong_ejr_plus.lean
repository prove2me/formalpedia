-- Prove2me | Theorems.hex_07.hex_1a.Thm_MixedPB_null_strong_ejr_plus
-- name    : MixedPB.null_strong_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:33:26.440487+00:00
-- url     : https://prove2.me/theorems/071a4d40-2933-5aa6-b397-6077cabcace5
-- title:
--   Null pre-allocation satisfies Strong EJR+
-- statement:
--   The Null pre-allocation method guarantees $\alpha$-budget Strong EJR+ up to any project, for arbitrary positive satisfaction values. This is the analogue of Theorem 1 (stated there for EJR+ with cost satisfaction) for the general satisfaction model of Section 7.2.
--
--   Let $I$ be a participatory-budgeting instance with budget $B$, and let $\mu(q)>0$ be satisfaction values. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - voter budgets $b$ obtained by the Null method, i.e. rebalancing (Definition 7) of the zero payment profile $\pi\equiv0$.
--
--   Then the final outcome of the mixed rule satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11): for every $p\notin P^*$ and every $N'$ with $N'\cap N_p\ne\emptyset$, some voter $i\in N'$ satisfies
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\mu(q)\min\Big\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\frac{c(p)}{|N'\cap N_p|\,\mu(p)}\Big\}>\alpha\frac{B}{n}.
--   $$
--
--   The paper proves Strong EJR+ only for the Value-Based method (Theorem 5) and EJR+ for the Null method (Theorem 1). This statement fills the remaining combination.
-- source:
--   Generalization of Theorem 1 (Null, EJR+) of Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke) to Strong EJR+ (Definition 11, Section 7.2, general satisfaction); arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem null_strong_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α (fun _ => 0) b)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G α final := by sorry

end MixedPB
