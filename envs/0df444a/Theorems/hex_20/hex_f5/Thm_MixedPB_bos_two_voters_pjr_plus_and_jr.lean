-- Prove2me | Theorems.hex_20.hex_f5.Thm_MixedPB_bos_two_voters_pjr_plus_and_jr
-- name    : MixedPB.bos_two_voters_pjr_plus_and_jr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:34.18043+00:00
-- url     : https://prove2.me/theorems/20f527c8-a1dd-5a5a-8073-7661ba6a8341
-- title:
--   BOS with two voters satisfies PJR+ and JR
-- statement:
--   With two voters, the Method of Equal Shares with Bounded Overspending (BOS) satisfies PJR+ and JR up to any project.
--
--   Let $I$ be an approval-based participatory budgeting instance with exactly two voters, approval sets $A_1,A_2$, positive costs $c$, and budget $B$. Let $Q$ be any outcome of BOS with budget $B$ and initial voter budgets $B/2$. Then:
--
--   1. **PJR+ up to any project.** For every nonempty $N'\subseteq\{1,2\}$ and every project $p\notin Q$ approved by all of $N'$,
--   $$
--   \frac{|N'|\,B}{2}<c\Big(\big\{q\in Q:q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p).
--   $$
--   2. **JR up to any project.** If moreover every member of $N'$ is unrepresented in $Q$, then
--   $$
--   \frac{|N'|\,B}{2}<c(p).
--   $$
--
--   With three voters BOS already fails $\alpha$-JR for every $\alpha>0$. So $n\le2$ is exactly the range in which BOS guarantees these proportionality notions.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending); PJR+ / JR as in Brill & Peters (EC 2023)

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_two_voters_pjr_plus_and_jr {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    (∀ N' : Finset (Fin 2), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, (N'.card : ℝ) * I.budget / (2 : ℕ) < I.cost p) := by sorry

end MixedPB
