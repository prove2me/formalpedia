-- Prove2me | Theorems.hex_2a.hex_27.Thm_OptCorrEqEFG_T5_basicFIXP_slReduces_anyNash
-- name    : OptCorrEqEFG.T5.basicFIXP_slReduces_anyNash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:48.006153+00:00
-- url     : https://prove2.me/theorems/2a27ee47-ff20-5ad1-a30b-965d4ad9a0af
-- title:
--   Basic FIXP SL-reduces to Any-Nash in extensive-form games
-- statement:
--   The hardness half of Theorem 5.
--
--   An instance of **basic FIXP** is a nonempty bounded rational polytope $D\subseteq\mathbb R^n$, given by rational inequalities, together with an algebraic circuit over $\{+,-,\times,\div,\min,\max\}$ and rational constants. The circuit computes a continuous map $F:D\to D$ that is defined throughout $D$, and the solutions are the fixed points of $F$. **Any-Nash** asks for a behavioral Nash equilibrium of a finite extensive-form game with perfect recall. The claim is
--
--   $$
--   \text{basic FIXP}\ \le_{SL}\ \text{Any-Nash}.
--   $$
--
--   That is, from $(D,F)$ one computes in polynomial time a game $\Gamma$, indices $\rho(i)$ and rationals $a_i,b_i$ such that for every behavioral Nash equilibrium $y$ of $\Gamma$ the vector $x_i=a_i\,y_{\rho(i)}+b_i$ is a fixed point of $F$ in $D$.
--
--   Combined with the transitivity of SL-reductions, this gives the FIXP-hardness of Any-Nash, the hardness half of Theorem 5 of Cheval et al. The paper obtains it from the FIXP-hardness of Nash equilibria in normal-form games (Etessami and Yannakakis 2010, Theorem 18).
--
--   **Formalization Note.** `basicFIXP`, `SLReduces` and `anyNash` are the published definitions.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 5 (p. 7; restated pp. 19, 52), Section 6.2 and Appendix H.2 (pp. 52-56); Etessami–Yannakakis, On the complexity of Nash equilibria and other fixed points, SIAM J. Comput. 39(6), 2010, Theorem 18 (pp. 41-46)

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_58.hex_a4.Def_FixpReciprocal_FIXPComplete

set_option autoImplicit false

theorem OptCorrEqEFG.T5.basicFIXP_slReduces_anyNash :
    FixpReciprocal.SLReduces FixpReciprocal.basicFIXP OptCorrEqEFG.anyNash := by sorry
