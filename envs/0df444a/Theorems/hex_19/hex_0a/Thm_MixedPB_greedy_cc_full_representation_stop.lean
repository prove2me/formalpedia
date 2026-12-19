-- Prove2me | Theorems.hex_19.hex_0a.Thm_MixedPB_greedy_cc_full_representation_stop
-- name    : MixedPB.greedy_cc_full_representation_stop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:20:28.962512+00:00
-- url     : https://prove2.me/theorems/190ab3c4-9761-5c41-aa01-285cacdefd9f
-- title:
--   GreedyCC stopping: full representation iff fraction 1
-- statement:
--   The stopping condition "all voters have positive satisfaction" of **GreedyCC** (Appendix E) is exactly full representation in the sense of Definition 16, and at that point every GreedyCC score vanishes.
--
--   Let $I$ be a participatory budgeting instance with $n\ge1$ voters and let $P'\subseteq P$ be a partial outcome. Write
--
--   $$
--   \mathrm{rep}(P')=\frac{|\{i\in N : A_i\cap P'\ne\emptyset\}|}{n}
--   $$
--
--   for the fraction of represented voters (Definition 16). Then:
--
--   1. $\mathrm{rep}(P')=1$ if and only if every voter approves at least one project of $P'$;
--   2. in that case, for every project $p$, the numerator of its GreedyCC score vanishes:
--   $$
--   |\{i\in N_p : A_i\cap P'=\emptyset\}|=0 .
--   $$
--
--   GreedyCC "stops if there are no more affordable projects or all voters have positive satisfaction". By this result, the second condition is $\mathrm{rep}(P')=1$, and once it holds no project can raise representation further, consistent with [the marginal-gain identity](p2m:theorem/67007993-991e-5878-a6f6-7a22a1637cfb).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix E (PDF p. 33, GreedyCC stops if all voters have positive satisfaction) and Appendix G.5, Definition 16 (PDF p. 41)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem greedy_cc_full_representation_stop {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P' : Finset P) :
    (((Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card : ℝ) / n = 1 ↔
      ∀ i, (I.approvals i ∩ P').Nonempty) ∧
    ((∀ i, (I.approvals i ∩ P').Nonempty) →
      ∀ p, ((supporters I p).filter fun i => I.approvals i ∩ P' = ∅).card = 0) := by sorry

end MixedPB
