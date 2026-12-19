-- Prove2me | Theorems.hex_3c.hex_79.Thm_MixedPB_greedy_cc_representation_can_be_one_over_n_of_optimal
-- name    : MixedPB.greedy_cc_representation_can_be_one_over_n_of_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:29:14.877272+00:00
-- url     : https://prove2.me/theorems/3c79715c-6b25-52d4-88c1-3c263d2b55de
-- title:
--   GreedyCC can represent only $1/n$ of the optimum
-- statement:
--   Greedy Chamberlin–Courant can represent an arbitrarily small fraction of the voters that a feasible outcome represents.
--
--   For every number of voters $n\ge1$ there is an approval-based participatory budgeting instance $I$ with $n$ voters and budget $B$ with the following properties:
--
--   1. GreedyCC with budget $B$ (from the empty set) has an outcome.
--   2. *Every* GreedyCC outcome $Q$ represents exactly one voter: $|\{i : A_i\cap Q\neq\emptyset\}|=1$.
--   3. Some feasible set $S$ (with $c(S)\le B$) represents all $n$ voters.
--
--   So the fraction of represented voters (Definition 16 of the paper) achieved by GreedyCC can be as low as $1/n$ of the optimum.
--
--   A witness has $B=1$ and two projects. A project of cost $\tfrac1{2n}$ is approved only by voter $1$, so its score is $2n$. A project of cost $1$ is approved by everyone, so its score is $n$. GreedyCC takes the cheap project first, after which the universal project no longer fits.
--
--   This complements the paper's empirical observation that GreedyCC attains the highest representation: its per-unit-cost greedy choice gives no worst-case approximation guarantee for the represented fraction under costs.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant) and the Appendix definition of the fraction of represented voters (Definition 16)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_representation_can_be_one_over_n_of_optimal (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      (∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by sorry

end MixedPB
