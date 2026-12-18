-- Prove2me | Theorems.hex_19.hex_15.Thm_OptCorrEqEFG_etr_bilinear_of_quad_ball
-- name    : OptCorrEqEFG.etr_bilinear_of_quad_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:33.594951+00:00
-- url     : https://prove2.me/theorems/19158b35-827d-5f61-86af-3fb6b1531727
-- title:
--   ETR reduces to bilinear feasibility, given the ball bound
-- statement:
--   Conditional form of the reduction from the existential theory of the reals to bilinear feasibility on two simplices.
--
--   Fix $c\in\mathbb N$ and assume the following **ball bound with constant $c$**: for all $N,k$ and all integer matrices $A_1,\dots,A_k\in\mathbb Z^{(N+1)\times(N+1)}$ with entries of absolute value at most $2$, if the quadratic system
--   $$
--   \hat x^{\top}A_t\,\hat x=0\quad(t=1,\dots,k),\qquad \hat x=(1,x_1,\dots,x_N),
--   $$
--   has a real solution, then it has one with $|x_i|\le 2^{2^{c(N+1)}}$ for all $i$.
--
--   **Theorem.** Under this assumption the existential theory of the reals is polynomial-time many-one reducible to the feasibility of homogeneous bilinear systems with integer coefficients over two probability simplices:
--   $$
--   \mathsf{ETR}\le_p\{S:\ \exists x,y\in\Delta,\ x^{\top}A_t\,y=0\ \text{for every } t\}.
--   $$
--   Here ETR is the set of codes of true sentences $\exists x\in\mathbb R^n\,\varphi(x)$ with $\varphi$ a Boolean combination of equations and strict inequalities between terms built from $0,1$, the variables, $+$ and $\times$.
--
--   This isolates the elementary part of the $\exists\mathbb R$-hardness of bilinear feasibility (Gate encoding of the formula, rescaling into a simplex, homogenisation) from the quantitative real algebraic geometry, which enters only through the ball bound.
--
--   **Formalization Note** The hypothesis is exactly the statement of the companion theorem `OptCorrEqEFG.quad_ball_bound` with the constant $c$ fixed, so the unconditional reduction follows by combining the two. Reductions are `CookPvsNP.PolyReducible`; the target language is `OptCorrEqEFG.BilinearGame.language`.
-- source:
--   Schaefer and Štefankovič, Theory Comput. Syst. 60 (2017), Lemma 3.2 and Theorem 4.1 (pp. 5-9); Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Proposition 2 and Lemma 1, pp. 6-8

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
import Definitions.hex_b9.hex_11.Def_QuasiStrictNE_Supplement_ERComplete
open OptCorrEqEFG.BilinearGame ApproxPolySatCH.Main.Supplement

theorem OptCorrEqEFG.etr_bilinear_of_quad_ball (c : ℕ)
    (hball : ∀ (N k : ℕ) (A : Fin k → Fin (N + 1) → Fin (N + 1) → ℤ),
      (∀ t i j, |A t i j| ≤ 2) →
      (∃ x : Fin N → ℝ, ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) →
      ∃ x : Fin N → ℝ, (∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) ∧
        ∀ i, |x i| ≤ (2 : ℝ) ^ 2 ^ (c * (N + 1))) :
    CookPvsNP.PolyReducible ETRLanguage language := by sorry
