-- Prove2me | Theorems.hex_34.hex_26.Thm_MixedPB_bos_not_alpha_efficient
-- name    : MixedPB.bos_not_alpha_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:05:21.358077+00:00
-- url     : https://prove2.me/theorems/3426c09b-77b6-52f5-94b9-7a755f063b89
-- title:
--   BOS is not $\alpha$-efficient for any $\alpha>0$
-- statement:
--   The Method of Equal Shares with Bounded Overspending (BOS) gives no efficiency guarantee: for every $\alpha\in(0,1]$ it can fail $\alpha$-efficiency up to one project.
--
--   For every $\alpha\in(0,1]$ there is an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, costs $c$, budget $B$) with the following properties:
--
--   1. BOS with budget $B$ and equal initial voter budgets $B/n$ has at least one outcome.
--   2. *Every* BOS outcome $Q$ fails to be $\alpha$-efficient up to one project with respect to utilitarian welfare under cost satisfaction, $w(S)=\sum_i c(S\cap A_i)$.
--
--   The failure means two things:
--
--   - some set $S$ with $c(S)\le\alpha B$ has $w(S)>w(Q)$;
--   - for every $p\notin Q$, some such $S$ has $w(S)>w(Q\cup\{p\})$.
--
--   A witness takes an integer $s\ge 5/\alpha$ and $m=s^2$. A cohesive group of $s$ voters approves five shared projects of cost $s$ each. Each of $m$ further voters approves one private project of cost $1$. The budget is $B=s+m$, so every voter's initial budget is $1$.
--
--   BOS buys one shared project at ratio $1/s$, which exhausts the group's budgets. No further shared project is then BOS-affordable, and the remaining budget goes to low-welfare private projects. Welfare stays at most $3s^2$ even after adding any one project, whereas the five shared projects cost $5s\le\alpha B$ and give welfare $5s^2$.
--
--   Together with the analogous results for Sequential Phragmén and GreedyCC, none of the alternative rules of Appendix E has an efficiency guarantee.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending) and Definition 2 (efficiency up to one project, alpha-budget variant)

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_not_alpha_efficient (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by sorry

end MixedPB
