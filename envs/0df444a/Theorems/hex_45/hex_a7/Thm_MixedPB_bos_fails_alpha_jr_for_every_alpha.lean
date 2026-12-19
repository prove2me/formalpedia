-- Prove2me | Theorems.hex_45.hex_a7.Thm_MixedPB_bos_fails_alpha_jr_for_every_alpha
-- name    : MixedPB.bos_fails_alpha_jr_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:23:00.704711+00:00
-- url     : https://prove2.me/theorems/45a768a0-d8fe-5a30-8376-7af33b2f7eba
-- title:
--   BOS fails $\alpha$-JR up to any project for every $\alpha>0$
-- statement:
--   The Method of Equal Shares with Bounded Overspending (BOS) does not satisfy justified representation up to any project, even approximately.
--
--   For every $\alpha>0$ there is an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) with the following properties:
--
--   1. BOS with budget $B$ and equal initial voter budgets $B/n$ has at least one outcome.
--   2. *Every* BOS outcome $Q$ violates $\alpha$-JR up to any project. That is, there are a nonempty group $N'$ whose members are all unrepresented ($A_i\cap Q=\emptyset$ for $i\in N'$) and a project $p\notin Q$ approved by every member of $N'$ with
--   $$
--   c(p)\;\le\;\frac{\alpha\,|N'|\,B}{n}.
--   $$
--
--   A witness has three voters and $B=3$. A project of cost $3-\varepsilon/2$ is approved by two voters, and a project of cost $\varepsilon=\min(\alpha,1)$ is approved by the third voter. BOS buys the first project by overspending, the remaining budget is then too small, and the third voter stays unrepresented.
--
--   This contrasts with Greedy Chamberlin–Courant and Sequential Phragmén, which both satisfy JR up to any project with $\alpha=1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 and Appendix E (Method of Equal Shares with Bounded Overspending paragraph); BOS from Papasotiropoulos et al. 2024 (GPS+24a); JR in the PB sense

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_fails_alpha_jr_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ (∀ i ∈ N', I.approvals i ∩ Q = ∅) ∧
          ∃ p ∈ commonApproved I N' \ Q, I.cost p ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
