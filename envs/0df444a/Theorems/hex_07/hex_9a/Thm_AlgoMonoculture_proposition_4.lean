-- Prove2me | Theorems.hex_07.hex_9a.Thm_AlgoMonoculture_proposition_4
-- name    : AlgoMonoculture.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:10.979167+00:00
-- url     : https://prove2.me/theorems/079a9e5e-947a-57ab-9d3d-0e8fd8917077
-- title:
--   Proposition 4 — algorithmic players' expected payoff equals their agreement rate (coordination) and one minus it (coordinated divergence)
-- statement:
--   Let the common action set $A$ have $n>1$ elements. Let $\mathcal A:M\to\Delta(A)$ and $\mathcal A':M'\to\Delta(A)$ be algorithmic players with inputs $m\in M$ and $m'\in M'$. Player 1 plays a draw from $\mathcal A(m)$, and player 2 plays an independent draw from $\mathcal A'(m')$. Then for each player $i$:
--
--   - in the **coordination game**, player $i$'s expected payoff equals the agreement rate $\mathcal A(m)\cdot\mathcal A'(m')=\sum_a\mathcal A(m)(a)\,\mathcal A'(m')(a)$;
--   - in the **coordinated divergence game**, player $i$'s expected payoff equals $1-\mathcal A(m)\cdot\mathcal A'(m')$.
--
--   Differences from the source:
--   - encoding: actions A = {a_1, …, a_n} with n > 1, common to both players (A₁ = A₂ = A) → a finite type A with decidable equality and 1 < Fintype.card A; reason: every n-element label set is such a type and conversely; n is Fintype.card A (cast to ℝ where it appears in a payoff)
--   - encoding: a strategy is a distribution over actions → a vector σ : A → ℝ with σ ∈ stdSimplex ℝ A (σ ≥ 0, Σ σ = 1); reason: probability distributions on a finite set are exactly these vectors
--   - encoding: players 1 and 2; expected payoff under independent draws → Player.one / Player.two; expectedPayoff G i σ₁ σ₂ = Σ_a Σ_b σ₁(a) σ₂(b) u_i(a, b) (player 1 plays a); reason: the mixed extension of a two-player game is this bimatrix expectation; same values
--   - generalization: algorithmic players A, A' : M → Δ(A) on one input set M → P : AlgorithmicPlayer M A and P' : AlgorithmicPlayer M' A with possibly different input types M, M'; reason: covers more pairs of algorithms; the source case is M' = M
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Proposition 4, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_c5.hex_fc.Def_AlgoMonoculture_AlgorithmicPlayer

namespace AlgoMonoculture

open TwoPlayerGame

/-- Proposition 4 (arXiv:2604.09502v3, p. 9, PDF 10): when algorithmic players `(P, m)` and
`(P', m')` play (player 1 draws from `P(m)`, player 2 independently from `P'(m')`), each player's
expected payoff equals their agreement rate in the coordination game and one minus their agreement
rate in the coordinated divergence game. -/
theorem proposition_4 {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    {M M' : Type*} (P : AlgorithmicPlayer M A) (P' : AlgorithmicPlayer M' A) (m : M) (m' : M')
    (i : Player) :
    (coordinationGame A).expectedPayoff i (P.dist m) (P'.dist m') = P.agreementRate m P' m' ∧
    (divergenceGame A).expectedPayoff i (P.dist m) (P'.dist m') =
      1 - P.agreementRate m P' m' := by sorry

end AlgoMonoculture
