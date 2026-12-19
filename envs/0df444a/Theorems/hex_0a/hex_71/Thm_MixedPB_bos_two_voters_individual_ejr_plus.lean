-- Prove2me | Theorems.hex_0a.hex_71.Thm_MixedPB_bos_two_voters_individual_ejr_plus
-- name    : MixedPB.bos_two_voters_individual_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:27:23.452505+00:00
-- url     : https://prove2.me/theorems/0a713b85-8374-5e56-9d03-4ef6d748e430
-- title:
--   BOS with two voters: individual EJR+ up to any project
-- statement:
--   With two voters, the Method of Equal Shares with Bounded Overspending (BOS) gives every individual voter the full EJR+ up to any project guarantee.
--
--   Let $n=2$, let $B$ be the budget, and let $P^*$ be any BOS outcome, under any tie-breaking, started from the standard voter budgets $B/2$ and $P_0=\emptyset$. Then for every voter $i$ and every project $p\in A_i\setminus P^*$,
--
--   $$
--   \frac{B}{2}\;<\;c(A_i\cap P^*)+c(p).
--   $$
--
--   Equivalently, the condition of $1$-EJR+ up to any project holds for all singleton groups.
--
--   The number of voters cannot be raised to three. The instances of `MixedPB.bos_fails_alpha_ejr_plus_for_every_alpha` have $n=3$, and there a single voter certifies an $\alpha$-EJR+ violation for every $\alpha>0$. Overspending on a project that *other* voters share is what breaks the guarantee. With two voters, every project that voter $i$ does not approve is supported by the other voter alone, and such a project is never overspent while $i$ still has a ratio-$1$ offer available.
--
--   **Formalization Note** BOS outcomes are given by `IsBOSOutcome` from the definition module `Def_MixedPB_BOS`, which allows arbitrary tie-breaking. The claim holds for every outcome.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending) and Definition 3 (EJR+ up to any project); complements bos_fails_alpha_ejr_plus_for_every_alpha (n=3)

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_two_voters_individual_ejr_plus {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    ∀ i : Fin 2, ∀ p ∈ I.approvals i \ Q,
      I.budget / 2 < costSatisfaction I i Q + I.cost p := by sorry

end MixedPB
