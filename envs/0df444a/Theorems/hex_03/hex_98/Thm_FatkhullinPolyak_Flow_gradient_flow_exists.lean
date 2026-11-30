-- Prove2me | Theorems.hex_03.hex_98.Thm_FatkhullinPolyak_Flow_gradient_flow_exists
-- name    : FatkhullinPolyak.Flow.gradient_flow_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:49.798867+00:00
-- url     : https://prove2.me/theorems/03986818-ee16-5e6c-85a3-95693d21a528
-- title:
--   Global existence of the gradient flow $\dot K=-\nabla f(K)$ on $[0,\infty)$
-- statement:
--   Let $A\in\mathbb R^{n\times n}$, $B\in\mathbb R^{n\times m}$ with $B\neq0$, and $C\in\mathbb R^{r\times n}$ with $\operatorname{rank}C=r$, and let $Q,R,\Sigma$ be symmetric positive definite. Let $K_0\in\mathcal S$ be a stabilizing gain, i.e. $A-BK_0C$ is Hurwitz. Then the gradient flow (4.1)
--
--   $$\dot K(t)=-\nabla f(K(t)),\qquad K(0)=K_0,$$
--
--   has a solution defined for all $t\ge0$: there is a curve $K:[0,\infty)\to\mathbb R^{m\times r}$ with $K(0)=K_0$, $K(t)\in\mathcal S$ for every $t\ge0$, and whose entries have (one-sided at $t=0$) derivative $-\nabla f(K(t))$, where $\nabla f(K)=2(RKC-B^\top X(K))Y(K)C^\top$ is the gradient (3.3) of the LQR cost $f(K)=\mathrm{Tr}(X(K)\Sigma)$.
--
--   This is the existence part of Theorem 4.1. Local ODE theory alone does not give it, since $f$ is defined only on the open set $\mathcal S$; the solution exists globally because it cannot leave the compact sublevel set $\mathcal S_0=\{K\in\mathcal S: f(K)\le f(K_0)\}$.
--
--   **Formalization Note** A solution is expressed with the platform predicate `IsGradFlow`; derivatives are taken within $[0,\infty)$.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 10, Theorem 4.1 (existence of the solution for all t >= 0); proof p. 18, Appendix D.1

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_49.hex_16.Def_FatkhullinPolyak_Flow_GradientFlow

namespace FatkhullinPolyak.Flow

open Matrix

theorem gradient_flow_exists {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hC : C.rank = r) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin r) ℝ) (hK₀ : K₀ ∈ stabSet A B C) :
    ∃ K : ℝ → Matrix (Fin m) (Fin r) ℝ, IsGradFlow A B C Q R Sig K₀ K := by sorry

end FatkhullinPolyak.Flow
