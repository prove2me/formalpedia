-- Prove2me | Theorems.hex_18.hex_d3.Thm_MixedPB_ejr_plus_implies_pjr_plus_implies_jr
-- name    : MixedPB.ejr_plus_implies_pjr_plus_implies_jr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:51:59.445694+00:00
-- url     : https://prove2.me/theorems/18d3e19b-c624-5274-800d-0a1d88fe5d7f
-- title:
--   EJR+ $\Rightarrow$ PJR+ $\Rightarrow$ JR (up to any project)
-- statement:
--   This lemma records the implication chain between the three proportionality notions up to any project, in the cost-satisfaction setting with budget $B$ and $n$ voters, for any fixed $\alpha$ and outcome $P^*$.
--
--   1. **$\alpha$-EJR+ implies $\alpha$-PJR+.** Suppose that for every nonempty group $N'$ and every $p\notin P^*$ commonly approved by $N'$ some member $i\in N'$ has $\alpha|N'|B/n< c(A_i\cap P^*)+c(p)$. Then the union satisfaction also satisfies
--   $$
--   \alpha\frac{|N'|B}{n}<c\Big(P^*\cap\bigcup_{i\in N'}A_i\Big)+c(p).
--   $$
--   2. **$\alpha$-PJR+ implies $\alpha$-JR.** If the union condition above holds, then for every nonempty group $N'$ none of whose members approves a project of $P^*$, every commonly approved $p\notin P^*$ satisfies
--   $$
--   \alpha\frac{|N'|B}{n}<c(p).
--   $$
--
--   These implications organize the comparison of the Appendix E rules. MES satisfies all three notions with $\alpha=1$. Seq-Phragmén satisfies PJR+ and JR with $\alpha=1$, but EJR+ only with $\alpha=1/n$. GreedyCC satisfies only JR.
--
--   **Formalization Note** EJR+ is `EJRPlus` from `Def_MixedPB_EJRPlus`. PJR+ and JR are written out inline. The union satisfaction is the cost of the projects of $P^*$ approved by at least one member of $N'$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project) and Appendix B (EJR variants); PJR+ after Brill & Peters (EC 2023)

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_implies_pjr_plus_implies_jr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Q : Finset P) :
    (EJRPlus I α Q →
      ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        α * (N'.card : ℝ) * I.budget / (n : ℝ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    ((∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        α * (N'.card : ℝ) * I.budget / (n : ℝ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) →
      ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, α * (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p) := by sorry

end MixedPB
