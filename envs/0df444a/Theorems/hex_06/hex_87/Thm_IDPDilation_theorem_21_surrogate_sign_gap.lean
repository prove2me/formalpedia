-- Prove2me | Theorems.hex_06.hex_87.Thm_IDPDilation_theorem_21_surrogate_sign_gap
-- name    : IDPDilation.theorem_21_surrogate_sign_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:09.783227+00:00
-- url     : https://prove2.me/theorems/0687db0d-148b-5f13-a989-6394ee988c76
-- title:
--   The surrogate objective (27) satisfies $g(y)\ge0$ on feasible $y$, so $g\neq g'$ when $g'(y)<0$ (gap in the proof of Lig26 Theorem 21)
-- statement:
--   Consider the instance of (26) with $m_R=0$, $k=n_R=1$, $Y_R=(1)$, $u_R=1$, $c_R=-1$ and right-hand side $y=1$, i.e.
--
--   $$g'(1)=\min\{-x : x=1,\ 0\le x\le1\}.$$
--
--   Then:
--
--   1. the program is feasible and $g'(1)=-1$;
--   2. the recession term of (27) is $\max\{v(1)^\top z : z\in\operatorname{rec}(P),\ \|z\|_\infty\le1\}=0$, the maximum being attained at $z=0$;
--   3. consequently, for every $\beta\ge0$ and every value $S$ of the first term of (27),
--   $$g(1)=\max\{S,\ \beta\cdot0\}\ \ge\ 0\ >\ -1=g'(1).$$
--
--   Thus the claim "if $g'(y)<\infty$, then $g(y)=g'(y)$" in the proof of Theorem 21 of [Lig26] fails whenever $g'(y)<0$. In general, for feasible $y$ the recession term equals $0$ because $0\in\operatorname{rec}(P)$ and weak duality gives $v(y)^\top z\le0$ on $\operatorname{rec}(P)$, so (27) computes $\max\{g'(y),0\}$. Adding the lower bound $L=\sum_j\min(c_j,0)(u_R)_j\le g'(y)$ to the recession term, $g(y)=\max\{\cdot,\ \beta\cdot\max\{\cdots\}+L\}$, restores $g=g'$ on feasible $y$.
--
--   **Formalization Note** The dual vector is a triple $(z_X,z_Y,z_u)\in\mathbb R^0\times\mathbb R^1\times\mathbb R^1$, and $\|z\|_\infty\le1$ is imposed coordinatewise on $z_Y,z_u$ ($z_X$ is empty). The first term of (27) is left as an arbitrary real number $S$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'Set g(y) = max{ max{v(y)^⊤ z | ‖z‖∞ ≤ α, z ∈ P}, β · max{v(y)^⊤ z | ‖z‖∞ ≤ 1, z ∈ rec(P)} } (27) for some sufficiently large β > 0 … Duality shows that if g′(y) < ∞, then g(y) = g′(y).'

import Mathlib

namespace IDPDilation

theorem theorem_21_surrogate_sign_gap :
    ∃ (X : Matrix (Fin 0) (Fin 1) ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ) (bR : Fin 0 → ℝ)
      (uR c : Fin 1 → ℝ) (y : Fin 1 → ℝ),
      sInf {v : EReal | ∃ x : Fin 1 → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR ∧
        v = ((c ⬝ᵥ x : ℝ) : EReal)} = ((-1 : ℝ) : EReal) ∧
      IsGreatest ((fun z : (Fin 0 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
        {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ 0 ∧
          (∀ i, |z.2.1 i| ≤ 1) ∧ (∀ i, |z.2.2 i| ≤ 1)}) 0 ∧
      ∀ β : ℝ, 0 ≤ β → ∀ S : ℝ, (-1 : ℝ) < max S (β * 0) := by sorry

end IDPDilation
