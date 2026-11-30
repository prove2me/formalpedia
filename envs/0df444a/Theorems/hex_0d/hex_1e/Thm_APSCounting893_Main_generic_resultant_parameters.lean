-- Prove2me | Theorems.hex_0d.hex_1e.Thm_APSCounting893_Main_generic_resultant_parameters
-- name    : APSCounting893.Main.generic_resultant_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:58:40.076132+00:00
-- url     : https://prove2.me/theorems/0d1e2989-1915-59f2-80fc-4fcf93d0af51
-- title:
--   Generic normalization, line and separating-form parameters
-- statement:
--   Let $F:\mathbb C^n\to\mathbb C^{n+1}$ be a reduced map with $n>0$, image-closure dimension $n$, and degree bound $d\ge2$. There exist normalization coefficients $c$, a good open subset $U$ and a nonzero line direction $\alpha$ satisfying all conditions of the source's line construction. There is also a linear form $\ell_\lambda$ such that
--   $$
--   \ell_\lambda\ \text{is injective on }Y_0\cup\{0\},
--   \qquad
--   (c,\alpha,\lambda)\ \text{is algebraically independent over }\mathbb Q,
--   $$
--   where $Y_0=\{y\in\overline{\operatorname{im}F}:\pi_c(y)=0\}$ is the actual zero fiber.
--
--   This supplies simultaneous generic choices for the geometric resultant criterion. Algebraic independence is asserted for all coordinates together; the affine line meets the actual normalization-open set, and the separating condition includes the origin.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15 and the setup of Proposition 4.2, Theorem 5.3, and the generic-parameter argument preceding Equation (6.2), printed pp. 15–16, 23–24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.generic_resultant_parameters (F : ReducedMap) :
    ∃ (D : LineData F) (lambda : Affine ℂ (F.n+1)),
      Set.InjOn (separatingForm lambda) (zeroFiber F D.c ∪ {0}) ∧
      AlgebraicIndependent ℚ (Sum.elim lambda (Sum.elim D.alpha D.c)) := by sorry
