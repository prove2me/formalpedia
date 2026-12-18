-- Prove2me | Theorems.hex_33.hex_10.Thm_AlgoMonoculture_proposition_2
-- name    : AlgoMonoculture.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:40.779903+00:00
-- url     : https://prove2.me/theorems/33104e90-a1c0-50f3-9887-22644d075304
-- title:
--   Proposition 2 — in the coordination game the uniform strategy guarantees exactly 1/n against every opponent, and no strategy guarantees more
-- statement:
--   Let the common action set $A$ have $n>1$ elements, and consider the coordination game. For each player $i$:
--
--   1. the uniform distribution on $A$ is a mixed strategy, and it gives player $i$ expected payoff exactly $\frac1n$ against every mixed strategy of the other player;
--   2. $\frac1n$ is the highest expected payoff player $i$ can guarantee. If a mixed strategy $\sigma$ of player $i$ guarantees $c$ (that is, $c\le$ player $i$'s expected payoff against every mixed strategy of the other player), then $c\le\frac1n$.
--
--   Differences from the source:
--   - encoding: actions A = {a_1, …, a_n} with n > 1, common to both players (A₁ = A₂ = A) → a finite type A with decidable equality and 1 < Fintype.card A; reason: every n-element label set is such a type and conversely; n is Fintype.card A (cast to ℝ where it appears in a payoff)
--   - encoding: a strategy is a distribution over actions → a vector σ : A → ℝ with σ ∈ stdSimplex ℝ A (σ ≥ 0, Σ σ = 1); reason: probability distributions on a finite set are exactly these vectors
--   - encoding: players 1 and 2; expected payoff under independent draws → Player.one / Player.two; expectedPayoff G i σ₁ σ₂ = Σ_a Σ_b σ₁(a) σ₂(b) u_i(a, b) (player 1 plays a); reason: the mixed extension of a two-player game is this bimatrix expectation; same values
--   - reading: using uniform randomization, each player can guarantee 1/n independently of the other player's strategy → the uniform vector is in stdSimplex ℝ A and ownPayoff i (uniform A) τ = 1/n for every mixed strategy τ of the other player; reason: 'independently of the other player's strategy' is an equality against every opponent strategy, which implies the guarantee
--   - reading: this is the highest expected payoff that a player can guarantee → for every mixed strategy σ of player i and every c, Guarantees i σ c → c ≤ 1/n; reason: the maximin value over all own mixed strategies; together with the first clause it equals the printed value
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Proposition 2, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies

namespace AlgoMonoculture

open TwoPlayerGame

/-- Proposition 2 (arXiv:2604.09502v3, p. 8, PDF 9): in the coordination game with `n = |A| > 1`
actions, for each player `i`, the uniform distribution is a mixed strategy that earns player `i`
exactly `1/n` against every mixed strategy of the other player, and no mixed strategy of player
`i` guarantees more than `1/n`. -/
theorem proposition_2 {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    (i : Player) :
    uniform A ∈ stdSimplex ℝ A ∧
    (∀ τ ∈ stdSimplex ℝ A, (coordinationGame A).ownPayoff i (uniform A) τ = 1 / (Fintype.card A : ℝ)) ∧
    (∀ σ ∈ stdSimplex ℝ A, ∀ c : ℝ, (coordinationGame A).Guarantees i σ c →
      c ≤ 1 / (Fintype.card A : ℝ)) := by sorry

end AlgoMonoculture
