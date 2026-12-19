-- Prove2me | Theorems.hex_3e.hex_72.Thm_MixedPB_seq_phragmen_mixed_pjr_plus_from_supporter_payments
-- name    : MixedPB.seq_phragmen_mixed_pjr_plus_from_supporter_payments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:04:27.221138+00:00
-- url     : https://prove2.me/theorems/3e7256f6-8470-5816-9423-02cb84676cc3
-- title:
--   Pre-allocation + Seq-Phragmén satisfies $\alpha$-budget PJR+
-- statement:
--   This is a proportionality guarantee for the mixed rule *pre-allocation followed by Sequential Phragmén*.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N=\{1,\dots,n\}$, approval sets $A_i$, positive project costs $c$, and budget $B>0$. Let $\alpha\in\mathbb R$. Fix a pre-allocated set $P_0$ and a payment scheme $y=(y_{q,i})$ with:
--
--   1. $y_{q,i}\ge 0$ for every project $q$ and voter $i$;
--   2. $y_{q,i}=0$ whenever $q\notin A_i$, so only supporters pay;
--   3. $\sum_{i\in N}y_{q,i}=c(q)$ for every $q\in P_0$.
--
--   Each voter starts with the initial load $\pi_i=\sum_{q\in P_0}y_{q,i}$. Let $Q$ be any outcome of Sequential Phragmén run with budget $c(P_0)+\alpha B$, starting from the loads $\pi$ and the set $P_0$.
--
--   Then for every nonempty group $N'\subseteq N$ and every project $p\notin Q$ approved by all members of $N'$:
--
--   $$
--   \frac{\alpha\,|N'|\,B}{n}\;<\;c\Big(\big\{q\in Q : q\in A_i \text{ for some } i\in N'\big\}\Big)+c(p).
--   $$
--
--   In words, the outcome satisfies PJR+ for the phase-two budget $\alpha B$, measured in union satisfaction, up to any project. This holds with no assumption on how $P_0$ was chosen, as long as its cost is charged only to the voters who approve each pre-allocated project.
--
--   The result shows that seeding Sequential Phragmén with the loads of an earlier phase keeps its PJR+ guarantee for the budget spent in the later phase. The equal-split pre-allocation payment is a special case of $y$.
--
--   **Formalization Note** The run is `IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) π P₀ Q` with `π i = ∑ q ∈ P₀, y q i`. The payment scheme is quantified explicitly through the hypotheses `hy0`, `hyA` and `hysum`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, mixed-rule framework (pre-allocation P0 followed by a rule with budget c(P0)+alpha*B) and Appendix E (Sequential Phragmen); PJR+ as in Brill & Peters (EC 2023), union-satisfaction analogue

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_mixed_pjr_plus_from_supporter_payments {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (y : P → Fin n → ℝ) (hy0 : ∀ q i, 0 ≤ y q i)
    (hyA : ∀ q i, q ∉ I.approvals i → y q i = 0)
    (hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget)
      (fun i => ∑ q ∈ P₀, y q i) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      α * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by sorry

end MixedPB
