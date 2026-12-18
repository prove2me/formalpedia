-- Prove2me | Theorems.hex_32.hex_0b.Thm_MixedPB_theorem_3_greedy_equal_split_ejr_plus_two_scaled
-- name    : MixedPB.theorem_3_greedy_equal_split_ejr_plus_two_scaled
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:32:57.149724+00:00
-- url     : https://prove2.me/theorems/320b2c92-fbdd-5f85-b3a4-9b9a1cc7bda6
-- title:
--   Theorem 3 with $\alpha$ lowered to $\tfrac{19}{20}\alpha_{\text{Equal-Split}}$
-- statement:
--   This is a weakened form of Theorem 3, with the proportionality level lowered by a constant factor.
--
--   Run Greedy with budget $B_G$ on the empty set, giving the pre-selected set $P_0$. Let $\pi$ be the Equal-Split payments for $P_0$, i.e. each supporter of $p\in P_0$ pays $c(p)/|N_p|$. Let $b$ be the rebalanced voter-budget profile of total $B_{\mathrm{MES}}-c(P_0)$, and $\alpha_{\text{Equal-Split}}$ its minimum voter budget share. Then run MES with cost satisfaction from $P_0$ with budgets $b$, under an arbitrary tie-breaking, possibly followed by further rules. The statement asserts that the final outcome $P^*$ satisfies
--   $$\tfrac{19}{20}\,\alpha_{\text{Equal-Split}}\text{-budget EJR+ up to any two projects.}$$
--   That is, for every nonempty group $N'$ and every two projects $Q\subseteq \bigcap_{i\in N'}A_i\setminus P^*$, some $i\in N'$ has
--   $$c(A_i\cap P^*)+c(Q) \;>\; \tfrac{19}{20}\,\alpha_{\text{Equal-Split}}\,\frac{|N'|\,B}{n}.$$
--
--   Theorem 3 of the source claims this with the factor $1$ in place of $19/20$. That claim fails at the boundary: in the counterexample to Theorem 3 the inequality holds with equality. This weakened version asks whether the failure is only a boundary effect.
--
--   **Formalization Note** Identical to `MixedPB.theorem_3_greedy_equal_split_ejr_plus_two` except that the conclusion is `EJRPlusK I (19 / 20 * αE) 2 final`.
-- source:
--   arXiv:2606.23320v2, Theorem 3 (p. 12) and its proof (p. 23); weakened by the factor 19/20 to test the robustness of the counterexample

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Weakened Theorem 3, PDF p. 12: the guarantee level `α_Equal-Split` is lowered to
`(19/20) α_Equal-Split`.  Otherwise identical to `theorem_3_greedy_equal_split_ejr_plus_two`. -/
theorem theorem_3_greedy_equal_split_ejr_plus_two_scaled
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .standard B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlusK I (19 / 20 * αE) 2 final := by sorry

end MixedPB
