-- Prove2me | Theorems.hex_46.hex_51.Thm_MixedPB_bos_two_voters_ejr_plus
-- name    : MixedPB.bos_two_voters_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:32:58.643903+00:00
-- url     : https://prove2.me/theorems/4651d3bd-2826-5839-a0a4-8b06a513393e
-- title:
--   BOS with two voters satisfies EJR+ up to any project
-- statement:
--   With two voters, every outcome of the Method of Equal Shares with Bounded Overspending (BOS) satisfies EJR+ up to any project.
--
--   Let $n=2$, let $B$ be the budget, and let $P^*$ be any BOS outcome, under any tie-breaking, started from the standard voter budgets $B/2$ and $P_0=\emptyset$. Then $P^*$ satisfies EJR+ up to any project with $\alpha=1$: for every nonempty group $N'$ and every project $p\notin P^*$ approved by all of $N'$, some $i\in N'$ has
--
--   $$
--   \frac{|N'|\,B}{2}\;<\;c(A_i\cap P^*)+c(p).
--   $$
--
--   The guarantee breaks down with three voters. The instances of `MixedPB.bos_fails_alpha_ejr_plus_for_every_alpha` have $n=3$, and there BOS violates $\alpha$-EJR+ up to any project for every $\alpha>0$. Two voters is therefore exactly the boundary of BOS's proportionality guarantee.
--
--   The case of a single-voter group is `MixedPB.bos_two_voters_individual_ejr_plus`. For the whole electorate $N'=\{1,2\}$, the key point is that a project approved by both voters has a BOS offer of ratio $\rho/\alpha<1$ as long as both voters have money left and the budget still allows it. A project approved by only one voter always has ratio at least $1$. Consequently, until the commonly approved project stops fitting, the outcome contains private projects of at most one voter, and that voter's satisfaction is the entire spending.
--
--   **Formalization Note** BOS outcomes are given by `IsBOSOutcome` from the definition module `Def_MixedPB_BOS`, which allows arbitrary tie-breaking, and EJR+ is `EJRPlus` with $\alpha=1$ from `Def_MixedPB_EJRPlus`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending) and Definition 3 (EJR+ up to any project); boundary result vs bos_fails_alpha_ejr_plus_for_every_alpha (n=3)

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_two_voters_ejr_plus {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    EJRPlus I 1 Q := by sorry

end MixedPB
