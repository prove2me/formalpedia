-- Prove2me | Theorems.hex_3b.hex_61.Thm_MixedPB_theorem_3_ejr_plus_k_fails_below_full_share
-- name    : MixedPB.theorem_3_ejr_plus_k_fails_below_full_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:02:11.677267+00:00
-- url     : https://prove2.me/theorems/3b6193cd-57a6-5f94-b2fa-ad220d44fd66
-- title:
--   Theorem 3 fails for EJR+ up to $k$ projects at factor $1-\frac{1}{(k+2)(2k+1)}$
-- statement:
--   **Theorem 3 fails for EJR+ up to $k$ projects, already at a factor below $\alpha_E$, for every $k\ge1$.**
--
--   Fix $k\ge1$ and a real $\theta$ with
--   $$
--   \theta\ \ge\ 1-\frac{1}{(k+2)(2k+1)}.
--   $$
--   The following claim is false: for every instance, after Greedy (here: standard Greedy, from $\emptyset$, with budget $B_G\ge0$) with outcome $P_0$, Equal-Split payments $\pi$, any pre-allocation profile $b$ (Definition 7), the minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9), and any MES outcome $P^*$ with cost satisfaction from $P_0$, the outcome $P^*$ satisfies $\theta\alpha_E$-budget EJR+ up to $k$ projects.
--
--   **Counterexample.** Take $n=2k+3$ voters: a voter $j$, $k+1$ *members* and $k+1$ *outsiders*. The projects are:
--
--   1. $F$, cost $(k+2)(2k+1)k$, approved by $j$ and the outsiders;
--   2. $q$, cost $2k+1$, approved by $j$ only;
--   3. $E$, cost $(k+1)^2(2k+1)$, approved by the members;
--   4. $p_1,\dots,p_k$, cost $2k+2$ each, approved by $j$ and the members.
--
--   Greedy's budget is $B_G=c(F)+c(q)$, and Greedy selects $P_0=\{F,q\}$. Equal-Split and rebalancing give the water level $L=(k+1)(2k+1)$ and exhaust $j$'s budget. MES buys $E$ (tied with the $p_t$ at rate $1/(k+1)$), which exhausts the members, so $P^*=\{F,q,E\}$.
--
--   For the group $N'$ of $j$ and the members and $Q=\{p_1,\dots,p_k\}$, every $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+c(Q)=(k+2)L-(k+1)=\Big(1-\frac{1}{(k+2)(2k+1)}\Big)\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   This strengthens [the equality counterexample](p2m:theorem/b94cf6da-6373-53d9-b10f-1489701676c6). For $k=1$ it shows that $\tfrac89\alpha_E$-budget EJR+ fails. Compare [the positive result](p2m:theorem/b658d22f-a0eb-5b7d-a6a2-3aa968e6fefb): $\alpha_E\frac{k-2}{k-1}$-budget EJR+ up to $k$ projects holds for $k\ge3$.
--
--
--   **Update:** [a sharper counterexample](p2m:theorem/5da0a04c-50c8-577c-9e66-84ed42e6db28) shows that the guarantee fails for every $\theta>1-\frac1{4k+2}$, of order $1-\Theta(1/k)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_ejr_plus_k_fails_below_full_share (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1)) ≤ θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (θ * αE) k Pstar) := by sorry

end MixedPB
