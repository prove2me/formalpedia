-- Prove2me | Theorems.hex_0e.hex_8e.Thm_OptCorrEqEFG_QuadSimplex_toBilinear_feasible_iff
-- name    : OptCorrEqEFG.QuadSimplex.toBilinear_feasible_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:25.397321+00:00
-- url     : https://prove2.me/theorems/0e8e4592-8743-59ce-b998-c9d12717c649
-- title:
--   Homogenisation: corner-simplex quadratic ⇔ bilinear feasibility
-- statement:
--   Homogenisation of a quadratic system on the corner simplex into a homogeneous bilinear system on two simplices.
--
--   Let $S$ be a system of $k$ quadratic equations whose coefficients $(a_t)_{ij}\in\mathbb Z$ are indexed by $i,j\in\{0,\dots,n-1\}$. For a point $x$ of the probability simplex $\Delta_n=\{x\in\mathbb R^n_{\ge0}:\sum_i x_i=1\}$, put $\hat x=(1,x_1,\dots,x_{n-1})$: coordinate $0$ of $x$ is a slack, and in the equations index $0$ stands for the constant $1$. The *corner-simplex feasibility* of $S$ asks for $x\in\Delta_n$ with
--   $$
--   \sum_{i,j}(a_t)_{ij}\,\hat x_i\hat x_j=0\qquad(t=1,\dots,k).
--   $$
--   The homogenised system $S'$ has $k+n$ bilinear equations in $(x,y)\in\Delta_n\times\Delta_n$. The first $k$ come from substituting $1=\sum_a x_a$ (respectively $\sum_b y_b$) for the constant coordinate. The remaining $n$ equations are $x_r\sum_b y_b-y_r\sum_a x_a=0$.
--
--   **Theorem.** $S'$ has a solution $x,y\in\Delta_n$ with $x^\top A'_t\,y=0$ for every $t$ if and only if $S$ is feasible on the corner simplex.
--
--   This is the last step of the reduction from the existential theory of the reals to bilinear feasibility on two simplices: the difference equations force $x=y$, and on the simplex the homogenised equations coincide with the original quadratic ones.
--
--   **Formalization Note** $S'$ is `OptCorrEqEFG.QuadSimplex.toBilinear S`; bilinear feasibility is `OptCorrEqEFG.BilinearGame.Feasible` and corner-simplex feasibility is `OptCorrEqEFG.QuadSimplex.Feasible`.
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Lemma 1 and the proof of Proposition 2, pp. 6-7

import Definitions.hex_e4.hex_ce.Def_OptCorrEqEFG_QuadSimplex

theorem OptCorrEqEFG.QuadSimplex.toBilinear_feasible_iff (S : OptCorrEqEFG.BilinearGame.System) :
    OptCorrEqEFG.BilinearGame.Feasible (OptCorrEqEFG.QuadSimplex.toBilinear S) ↔
      OptCorrEqEFG.QuadSimplex.Feasible S := by sorry
