-- Prove2me | Theorems.hex_35.hex_6c.Thm_MixedPB_theorem_1_spending_per_satisfaction_gt
-- name    : MixedPB.theorem_1_spending_per_satisfaction_gt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:08:48.961648+00:00
-- url     : https://prove2.me/theorems/356c2e65-23a3-5a1c-8d70-2718c0e5d856
-- title:
--   Theorem 1 proof: spending per satisfaction exceeds $1/|N^\prime|$
-- statement:
--   **Spending per unit of satisfaction in the proof of Theorem 1.**
--
--   Let $I$ be a participatory-budgeting instance with $n$ voters and budget $B$, let $\alpha$ be the available budget share, $P^*$ an outcome, $p$ a project, and $N'$ a nonempty voter group. Let $b^r_i$ be numbers (the remaining MES budgets of the voters when $\mathrm{MES}_{\text{Null}}$ terminates). Suppose
--
--   1. the voters in $N'$ cannot afford $p$: $\sum_{i\in N'}b^r_i<c(p)$;
--   2. the group witnesses a violation of $\alpha$-budget EJR+ up to any project: $c(A_i\cap P^*)+c(p)\le\frac{|N'|}{n}\alpha B$ for all $i\in N'$.
--
--   Then the voters of $N'$ spent more than $1/|N'|$ per unit of satisfaction received:
--
--   $$
--   \frac{\sum_{i\in N'}\big(\frac{\alpha B}{n}-b^r_i\big)}{\sum_{i\in N'}c(A_i\cap P^*)}>\frac{\frac{|N'|\alpha B}{n}-c(p)}{|N'|\big(\frac{|N'|\alpha B}{n}-c(p)\big)}=\frac1{|N'|}.
--   $$
--
--   This is the displayed estimate in the proof of Theorem 1 (Section 5). It forces some project bought by $\mathrm{MES}_{\text{Null}}$ to have been purchased at a rate above $1/|N'|$.
--
--   **Formalization Note** The ratio is stated in cross-multiplied form, $\sum_{i\in N'}c(A_i\cap P^*)<|N'|\sum_{i\in N'}(\alpha B/n-b^r_i)$, which avoids dividing by a possibly zero total satisfaction.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 5, proof of Theorem 1, PDF pp. 10-11: displayed ratio "spending by voters in N / satisfaction of voters in N > (|N| alpha B/n - c(p)) / (|N|(|N| alpha B/n - c(p))) = 1/|N|".

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem theorem_1_spending_per_satisfaction_gt {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) (p : P) (N' : Finset (Fin n))
    (hN' : N'.Nonempty) (br : Fin n → ℝ)
    (hbr : ∑ i ∈ N', br i < I.cost p)
    (hviol : ∀ i ∈ N', costSatisfaction I i Pstar + I.cost p ≤
      (N'.card : ℝ) / n * (α * I.budget)) :
    ∑ i ∈ N', costSatisfaction I i Pstar <
      (N'.card : ℝ) * ∑ i ∈ N', (α * I.budget / n - br i) := by sorry

end MixedPB
