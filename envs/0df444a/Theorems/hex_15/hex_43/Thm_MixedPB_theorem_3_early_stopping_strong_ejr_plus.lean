-- Prove2me | Theorems.hex_15.hex_43.Thm_MixedPB_theorem_3_early_stopping_strong_ejr_plus
-- name    : MixedPB.theorem_3_early_stopping_strong_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:42.803669+00:00
-- url     : https://prove2.me/theorems/15433bbe-789c-58fb-9312-e012ae9b095f
-- title:
--   Greedy (early stopping) + MES Equal-Split: $\alpha_{E}$-budget Strong EJR+
-- statement:
--   Run a mixed rule from the empty initial set. Its first rule is Greedy with early stopping (budget $B_G$, output $P_0$); its second is MES with cost satisfaction (budget $B_{MES}$); arbitrary later rules may follow. Let $\pi$ be the Equal-Split payments for $P_0$, $\pi_i=\sum_{p\in P_0\cap A_i} c(p)/|N_p|$. Let $b$ be the rebalanced voter budgets at the available share $\alpha=(B_{MES}-c(P_0))/B$, and
--
--   $$\alpha_{E}=\frac{n}{B}\min_{i}\bigl(\pi_i+b_i\bigr)$$
--
--   the minimum voter budget share. Then the final outcome $P^*$ satisfies $\alpha_E$-budget **Strong EJR+** under cost satisfaction (Definition 11 with $\mu=c$). For every unselected project $p\notin P^*$ and every voter group $N'$ containing a supporter of $p$, some $i\in N'$ satisfies
--
--   $$\frac{\alpha_E\,B}{n}\;<\;\sum_{q\in (P^*\cup\{p\})\cap A_i} c(q)\,\min\Bigl(\frac{1}{|N'\cap N_q|},\ \frac{1}{|N'\cap N_p|}\Bigr).$$
--
--   This strengthens the corrected Theorem 3 (`MixedPB.theorem_3_greedy_equal_split_ejr_plus_two_v2`): its guarantee is EJR+ up to any two projects, and here it becomes Strong EJR+, which in particular gives EJR+ up to one project. With standard Greedy, the "up to two projects" guarantee already fails for groups of three voters.
--
--   **Formalization Note.** Cost satisfaction is the `GeneralSatisfaction` structure with $\mu=c$, positive by `I.cost_pos`. Definition 11's term $\mu(q)\min\bigl(\tfrac{c(q)}{|N'\cap N_q|\mu(q)},\tfrac{c(p)}{|N'\cap N_p|\mu(p)}\bigr)$ becomes the expression above when $\mu=c$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv 2606.23320v2: Theorem 3 (p. 12), Theorem 5 (p. 18), Definition 11 (Strong EJR+), Section 3 (Greedy with early stopping, p. 6)

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem theorem_3_early_stopping_strong_ejr_plus
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αE final := by sorry

end MixedPB
