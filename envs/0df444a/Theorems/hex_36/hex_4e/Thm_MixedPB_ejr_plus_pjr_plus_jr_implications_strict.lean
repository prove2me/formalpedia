-- Prove2me | Theorems.hex_36.hex_4e.Thm_MixedPB_ejr_plus_pjr_plus_jr_implications_strict
-- name    : MixedPB.ejr_plus_pjr_plus_jr_implications_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:15:30.648555+00:00
-- url     : https://prove2.me/theorems/364e546e-ba0b-5087-b732-e60d3fd1c62a
-- title:
--   EJR+ ⇒ PJR+ ⇒ JR are strict implications
-- statement:
--   The implication chain $\alpha$-EJR+ $\Rightarrow$ $\alpha$-PJR+ $\Rightarrow$ $\alpha$-JR (all up to any project, with cost satisfaction) is strict in both steps, already for $\alpha=1$, $n=2$ voters and budget $B=2$.
--
--   1. **PJR+ does not imply EJR+.** Take projects $a,b,p$ with $c(a)=c(b)=1$ and $c(p)=\tfrac12$. Voter $1$ approves $\{a,p\}$ and voter $2$ approves $\{b,p\}$. The outcome $P^*=\{a,b\}$ satisfies $1$-PJR+: for every nonempty group $N'$ and every project $p'\notin P^*$ commonly approved by $N'$,
--   $$
--   \frac{|N'|\,B}{n}<c\Big(P^*\cap\bigcup_{i\in N'}A_i\Big)+c(p').
--   $$
--   However, $P^*$ violates $1$-EJR+ for the group $N'=\{1,2\}$ and the project $p$: each voter $i$ has
--   $$
--   c(A_i\cap P^*)+c(p)=\tfrac32\le 2=\frac{|N'|B}{n}.
--   $$
--   2. **JR does not imply PJR+.** Take projects $a,p$ with $c(a)=\tfrac12$ and $c(p)=1$, both approved by both voters. The outcome $P^*=\{a\}$ satisfies $1$-JR vacuously, since every voter approves a selected project. It violates $1$-PJR+ for $N'=\{1,2\}$ and $p$, because
--   $$
--   c(P^*)+c(p)=\tfrac32\le 2=\frac{|N'|B}{n}.
--   $$
--
--   Together with the chain $\alpha$-EJR+ $\Rightarrow$ $\alpha$-PJR+ $\Rightarrow$ $\alpha$-JR, this shows that the three notions used to compare the Appendix E rules form a strict hierarchy.
--
--   **Formalization Note** EJR+ is `EJRPlus` from `Def_MixedPB_EJRPlus`. PJR+ and JR are written out inline exactly as in `MixedPB.ejr_plus_implies_pjr_plus_implies_jr`, with $n=2$ written as the cast `((2 : ℕ) : ℝ)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project) and Appendix B/E (EJR variants, comparison of rules by EJR+/PJR+/JR); PJR+ after Brill & Peters (EC 2023). Strictness complement to MixedPB.ejr_plus_implies_pjr_plus_implies_jr.

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_pjr_plus_jr_implications_strict :
    (∃ (I : Instance 2 (Fin 3)) (Q : Finset (Fin 3)),
      (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        1 * (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
      ¬ EJRPlus I 1 Q) ∧
    (∃ (I : Instance 2 (Fin 2)) (Q : Finset (Fin 2)),
      (∀ N' : Finset (Fin 2), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, 1 * (N'.card : ℝ) * I.budget / (2 : ℕ) < I.cost p) ∧
      ¬ (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        1 * (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p)) := by sorry

end MixedPB
