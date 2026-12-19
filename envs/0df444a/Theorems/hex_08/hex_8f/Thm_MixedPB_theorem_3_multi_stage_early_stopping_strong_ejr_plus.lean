-- Prove2me | Theorems.hex_08.hex_8f.Thm_MixedPB_theorem_3_multi_stage_early_stopping_strong_ejr_plus
-- name    : MixedPB.theorem_3_multi_stage_early_stopping_strong_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:28.100094+00:00
-- url     : https://prove2.me/theorems/088fd440-fc76-55fa-a860-def96cb808f8
-- title:
--   Theorem 3 with several early-stopping Greedy stages
-- statement:
--   Theorem 3 (early-stopping form) still holds when the single Greedy stage is replaced by any number of early-stopping Greedy stages.
--
--   Let $I$ be a participatory budgeting instance. Consider a mixed rule
--   $$
--   \mathrm{Mix} = [R_1, \dots, R_m, R_G, \mathrm{MES}, R'_1, \dots, R'_\ell]
--   $$
--   with a non-decreasing schedule of rule budgets $B_1 \le \dots \le B_m \le B_G \le B_{\mathrm{MES}} \le \dots$, run from $P_0 = \emptyset$, with final outcome $P^*$. The assumptions are:
--
--   1. each of $R_1, \dots, R_m, R_G$ implements Greedy with early stopping on $I$: on every input it returns a possible early-stopping Greedy outcome;
--   2. $P_{\mathrm{pre}}$ is the set selected after the stage $R_G$;
--   3. the MES stage uses the Equal-Split pre-allocation for $P_{\mathrm{pre}}$, with payments $\pi$, voter budgets $b$ forming a pre-allocation profile for the available share $(B_{\mathrm{MES}} - c(P_{\mathrm{pre}}))/B$, and minimum voter budget share $\alpha^{\mathrm{Equal\text{-}Split}}$;
--   4. the MES stage returns an MES outcome for these budgets.
--
--   Then $P^*$ satisfies $\alpha^{\mathrm{Equal\text{-}Split}}$-budget Strong EJR+ up to any project (for cost satisfaction).
--
--   For $m = 0$ this is the early-stopping form of Theorem 3, `MixedPB.theorem_3_early_stopping_strong_ejr_plus`. Several early-stopping Greedy stages with non-decreasing budgets produce an early-stopping Greedy outcome for the last of these budgets. Hence the proportionality guarantee of Theorem 3 survives splitting the Greedy part of the budget into several early-stopping stages.
--
--   **Formalization Note** Rules are deterministic `VotingRule`s; the hypothesis `hES` asks each Greedy-stage rule to return a valid early-stopping Greedy outcome on every input for the instance $I$. The prefix run `hpre` identifies $P_{\mathrm{pre}}$ inside the full mixed execution `hmix`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) in its early-stopping form, combined with Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself'; Definitions 7-9

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem theorem_3_multi_stage_early_stopping_strong_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P)) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (bs : List ℝ) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hES : ∀ R ∈ Rs ++ [GreedyR], ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (hmix : IsMixedExecution I (Rs ++ GreedyR :: MESR :: later)
      (bs ++ B_G :: B_MES :: laterBudgets) ∅ final)
    (hpre : MixedRun I (Rs ++ [GreedyR]) (bs ++ [B_G]) ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αE final := by sorry

end MixedPB
