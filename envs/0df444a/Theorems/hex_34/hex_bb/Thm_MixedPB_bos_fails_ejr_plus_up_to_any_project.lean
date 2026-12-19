-- Prove2me | Theorems.hex_34.hex_bb.Thm_MixedPB_bos_fails_ejr_plus_up_to_any_project
-- name    : MixedPB.bos_fails_ejr_plus_up_to_any_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:44:56.787624+00:00
-- url     : https://prove2.me/theorems/34bb0235-011a-5db6-a7b1-a7a32e5ca924
-- title:
--   BOS fails EJR+ up to any project
-- statement:
--   The [Method of Equal Shares with Bounded Overspending](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) does not satisfy EJR+ up to any project, even in the standard setting with equal initial budgets $B/n$ and no pre-selected projects (Section 6.4: "none of the above rules satisfy EJR+X").
--
--   There is a PB instance $I$ (with $n=3$ voters and $2$ projects) on which BOS has an outcome, and every outcome $Q$ violates EJR+ up to any project ($\alpha=1$). That is, for some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$,
--
--   $$
--   c(A_i\cap Q)+c(p)\le\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   **The instance.** Take $B=6$, so every voter starts with budget $2$. Voters $1$ and $2$ approve $p_0$ (cost $5$); voter $3$ approves $p_1$ (cost $2$). MES could not afford $p_0$, since its supporters hold only $4<5$. BOS, however, offers its supporters to pay a fraction $\alpha=4/5$ at $\rho=1/2$, so $\rho/\alpha=5/8$. Every $(\alpha,\rho)$-affordable pair for $p_1$ has $\rho/\alpha\ge1$. So BOS buys $p_0$, overspending its supporters' budgets, and then $p_1$ no longer fits ($5+2>6$). The unique outcome is $\{p_0\}$, and voter $3$ alone certifies the violation with $p_1$:
--
--   $$
--   0+2\le\frac{1\cdot 6}{3}=2.
--   $$
--
--   This is exactly the trade-off of bounded overspending: an expensive popular project can be bought even though its supporters cannot pay for it in full, at the expense of a voter group that MES would have served.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' ('As none of the above rules satisfy EJR+X ...'); Appendix E paragraph 'Method of Equal Shares with Bounded Overspending'

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

open MixedPB

namespace MixedPB

theorem bos_fails_ejr_plus_up_to_any_project :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → ¬ EJRPlus I 1 Q := by sorry

end MixedPB
