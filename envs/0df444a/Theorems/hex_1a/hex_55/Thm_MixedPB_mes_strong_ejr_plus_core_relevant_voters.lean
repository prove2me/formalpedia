-- Prove2me | Theorems.hex_1a.hex_55.Thm_MixedPB_mes_strong_ejr_plus_core_relevant_voters
-- name    : MixedPB.mes_strong_ejr_plus_core_relevant_voters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:09.017439+00:00
-- url     : https://prove2.me/theorems/1a553fe3-edf1-55d4-9e2e-ccab576f450e
-- title:
--   Strong EJR+ core of MES with bounds only for relevant voters
-- statement:
--   This generalizes the Strong EJR+ core of the Method of Equal Shares (Skowron's argument, used in the proof of Theorem 5). The pre-allocation payment bound is required only for the voters the argument actually uses.
--
--   **Setting.** Let $\mu(q)>0$ be satisfaction values. Consider any terminal run of MES with satisfaction $\mu$, starting from pre-selected projects $P_0$ and nonnegative voter budgets $(b_i)$, and let $P^*$ be its outcome. Let $p\notin P^*$, let $N'$ be a voter group with $N'\cap N_p\neq\emptyset$, and write
--   $$
--   X_q=\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\qquad m(q)=\mu(q)\min\{X_q,X_p\}.
--   $$
--   Let $(\pi_i)$ be pre-allocation payments and $A$ a real number such that:
--
--   1. $A\le \pi_i+b_i$ for every $i\in N'$;
--   2. $\pi_i\le\sum_{q\in P_0\cap A_i}m(q)$ for every *relevant* voter $i\in N'$. A voter is relevant if $i\in N_p$, or if $i\in N_q$ for some $q\in P^*\setminus P_0$ with $X_q\le X_p$;
--   3. $\sum_{q\in(P^*\cup\{p\})\cap A_i}m(q)\le A$ for every $i\in N'$.
--
--   **Conclusion.** These conditions are contradictory: a terminal MES run cannot leave $p$ unselected under them.
--
--   Compared with `MixedPB.mes_strong_ejr_plus_core`, condition 2 is not required for voters of $N'$ that neither support $p$ nor support a project bought by MES with a smaller cap. This is what makes the voter-specific Value-Based method of Appendix C work.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), proof of Theorem 5, Case 1 (Skowron-style argument, Appendix B), generalized as needed for Appendix C (voter-specific threshold values); arXiv 2606.23320v2

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_strong_ejr_plus_core_relevant_voters {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (pre : Finset P)
    (b π : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (Pstar : Finset P)
    (hmes : IsMESOutcome I μ pre b Pstar)
    (p : P) (hp : p ∉ Pstar) (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (A : ℝ) (hA : ∀ i ∈ N', A ≤ π i + b i)
    (hπ : ∀ i ∈ N', (i ∈ supporters I p ∨ ∃ q ∈ Pstar, q ∉ pre ∧ i ∈ supporters I q ∧
        I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) ≤
          I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) →
      π i ≤ ∑ q ∈ pre ∩ I.approvals i, μ q *
        min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q))
          (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)))
    (hviol : ∀ i ∈ N', ∑ q ∈ insert p Pstar ∩ I.approvals i, μ q *
        min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q))
          (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) ≤ A) :
    False := by sorry

end MixedPB
