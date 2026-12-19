-- Prove2me | Theorems.hex_34.hex_7a.Thm_MixedPB_strong_ejr_term_cost_eq_div_max
-- name    : MixedPB.strong_ejr_term_cost_eq_div_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:28:56.04696+00:00
-- url     : https://prove2.me/theorems/347abcf8-0820-5384-9d80-a29a33f21074
-- title:
--   Strong EJR+ term for cost satisfaction: $c(p^\prime)/\max\{|N^\prime\cap N_{p^\prime}|,|N^\prime\cap N_p|\}$
-- statement:
--   **The Strong EJR+ term for cost satisfaction as a division by a maximum.**
--
--   Let $I$ be a participatory-budgeting instance with positive costs, and take the satisfaction function to be the cost, $\mu=c$. Let $N'$ be a voter group and $p,p'$ projects with $N'\cap N_p\neq\emptyset$ and $N'\cap N_{p'}\neq\emptyset$. Then the summand of Definition 11 for $p'$ (relative to the candidate project $p$) satisfies
--
--   $$
--   c(p')\cdot\min\Big\{\frac{c(p')}{|N'\cap N_{p'}|\,c(p')},\ \frac{c(p)}{|N'\cap N_p|\,c(p)}\Big\}=\frac{c(p')}{\max\{|N'\cap N_{p'}|,\ |N'\cap N_p|\}} .
--   $$
--
--   This is the first equality in the displayed chain in the proof of Proposition 10 (Appendix F), where it is used with $N'=N_p$ to bound the Strong EJR+ sums of the voters in $N_p$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Appendix F, proof of Proposition 10, Case 1 (PDF p. 34), first equality of the displayed chain; Definition 11 (Section 7.2).

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB

theorem strong_ejr_term_cost_eq_div_max {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (hG : G.μ = I.cost)
    (N' : Finset (Fin n)) (p q : P)
    (hp : (N' ∩ supporters I p).Nonempty) (hq : (N' ∩ supporters I q).Nonempty) :
    strongEJRTerm I G N' p q =
      I.cost q / max ((N' ∩ supporters I q).card : ℝ) ((N' ∩ supporters I p).card : ℝ) := by sorry

end MixedPB
