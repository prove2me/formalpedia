-- Prove2me | Theorems.hex_39.hex_ab.Thm_MixedPB_represented_voters_fraction_basic
-- name    : MixedPB.represented_voters_fraction_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:21.38613+00:00
-- url     : https://prove2.me/theorems/39ab0480-1087-55dd-894a-1633ac9c9b74
-- title:
--   Fraction of represented voters: range, monotonicity, lower bound
-- statement:
--   Basic properties of the **fraction of represented voters** (Definition 16).
--
--   Let $I=(B,P,A,c)$ be a participatory budgeting instance with $n\ge 1$ voters. For an outcome $P^*\subseteq P$, Definition 16 measures the fraction of represented voters, that is, of voters with non-zero satisfaction:
--
--   $$
--   \mathrm{rep}(P^*)=\frac{|\{i\in N : A_i\cap P^*\neq\emptyset\}|}{n}.
--   $$
--
--   For all outcomes $P^*,P'\subseteq P$:
--
--   1. $0\le \mathrm{rep}(P^*)\le 1$;
--   2. (monotonicity) if $P^*\subseteq P'$, then $\mathrm{rep}(P^*)\le\mathrm{rep}(P')$;
--   3. (single-project lower bound) for every $p\in P^*$ with supporter set $N_p$, $\;|N_p|/n\le \mathrm{rep}(P^*)$.
--
--   The measure is used in Appendix G.5 to compare mixed rules containing GreedyCC, which maximizes the number of voters with non-zero satisfaction. These properties show that it is a normalized, monotone representation measure bounded below by the support of any selected project.
--
--   **Formalization Note** The measure is written inline as the real number `(card (univ.filter fun i => (A_i ∩ P*).Nonempty)) / n`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix G.5, PDF p. 41, Definition 16 (fraction of represented voters)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem represented_voters_fraction_basic {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar P' : Finset P) :
    (0 ≤ ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ∧
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ≤ 1) ∧
    (Pstar ⊆ P' →
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ≤
        ((Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card : ℝ) / n) ∧
    (∀ p ∈ Pstar, ((supporters I p).card : ℝ) / n ≤
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n) := by sorry

end MixedPB
