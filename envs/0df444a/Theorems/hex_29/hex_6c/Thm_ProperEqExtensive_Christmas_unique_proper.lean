-- Prove2me | Theorems.hex_29.hex_6c.Thm_ProperEqExtensive_Christmas_unique_proper
-- name    : ProperEqExtensive.Christmas.unique_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:47:21.55397+00:00
-- url     : https://prove2.me/theorems/296c067d-3191-5660-85e5-2d69861caf3e
-- title:
--   Matching pennies on Christmas day: the sensible equilibrium is the unique normal-form proper equilibrium
-- statement:
--   This is the claim of Appendix A that the sensible equilibrium is the unique normal-form proper equilibrium of "matching pennies on Christmas day".
--
--   In this zero-sum extensive-form game of Miltersen and Sørensen, player 1 chooses Heads or Tails and whether to offer a \$1 gift. Player 2 observes only whether the gift was offered and guesses Heads or Tails. Player 2 receives \$2, \$1, \$1 or \$0 according to whether its guess is right or wrong and whether the gift was offered.
--
--   Let $x^\star$ be the profile in which player 1 plays Heads and Tails with probability $\tfrac12$ each and never offers the gift, and player 2 guesses Heads with probability $\tfrac12$ at both of its information sets. In sequence form,
--
--   $$x^\star_1=\bigl(1,\tfrac12,\tfrac12,0,\tfrac12,0,\tfrac12\bigr),\qquad x^\star_2=\bigl(1,\tfrac12,\tfrac12,\tfrac12,\tfrac12\bigr).$$
--
--   Then a profile $x$ is a normal-form proper equilibrium (as a point of the product of the sequence-form polytopes) if and only if
--
--   $$x=x^\star .$$
--
--   The source contrasts this with the quasi-perfect equilibria of the same game, which include the non-sensible profile in which player 2 always guesses Heads after a gift. The theorem confirms that normal-form properness alone selects the sensible equilibrium.
--
--   **Formalization Note** The game and $x^\star$ are those of `Definitions.Def_ProperEqExtensive_Christmas`. Normal-form proper equilibrium points are `EFG.IsNFProperEqPoint`, as in Section 2.1 of the source (expectations of normal-form proper equilibria over pure sequence-form strategies).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, p. 19 (PDF p. 21): 'This is indeed the unique normal-form proper equilibrium of the game [Miltersen and Sørensen, 2008]'; Figure 2.

import Mathlib
import Definitions.hex_62.hex_be.Def_ProperEqExtensive_Christmas

namespace ProperEqExtensive.Christmas

open ProperEqExtensive

theorem unique_proper (x : game.Profile) : game.IsNFProperEqPoint x ↔ x = xstar := by sorry

end ProperEqExtensive.Christmas
