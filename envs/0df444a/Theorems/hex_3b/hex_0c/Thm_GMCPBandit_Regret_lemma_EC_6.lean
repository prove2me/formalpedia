-- Prove2me | Theorems.hex_3b.hex_0c.Thm_GMCPBandit_Regret_lemma_EC_6
-- name    : GMCPBandit.Regret.lemma_EC_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:38:53.526455+00:00
-- url     : https://prove2.me/theorems/3b0cf0d9-7914-5bda-a026-e7d49b7e29a8
-- title:
--   Lemma EC.6: restricted eigenvalue on an i.i.d. sub-sample gives $\frac{|A|\kappa}{2ns}\|u_S\|_1^2\le u^\top\nabla^2L(\xi)u$
-- statement:
--   Let $(x_j,r_j)$, $j=1,\dots,n$, be samples and $\xi$ a parameter, and write $c_j=f''(r_j\mid x_j^\top\xi)\ge0$ (A.5: $f$ is convex in $\eta$). The Hessian of the negative log-likelihood $L(\beta)=\frac1n\sum_{j=1}^nf(r_j\mid x_j^\top\beta)$ gives the quadratic form
--   $$u^\top\nabla^2L(\xi)u=\frac1n\sum_{j=1}^n c_j\,(x_j^\top u)^2,$$
--   and for a nonempty sub-sample $A\subseteq\{1,\dots,n\}$ (in the paper, the i.i.d. random samples) $u^\top\nabla^2L_A(\xi)u=\frac1{|A|}\sum_{j\in A}c_j(x_j^\top u)^2$. If
--   $$\frac{\kappa}{2s}\|u_S\|_1^2\le u^\top\nabla^2L_A(\xi)u,$$
--   then
--   $$\frac{|A|\kappa}{2ns}\|u_S\|_1^2\le u^\top\nabla^2L(\xi)u .$$
--
--   This is how the paper passes the restricted eigenvalue condition from the i.i.d. sub-sample to the whole, non-i.i.d. sample: the extra samples only add nonnegative terms, and the normalization costs the factor $|A|/n$.
--
--   **Formalization Note** The curvatures $c_j$ are abstract nonnegative reals and the quadratic forms are written as the explicit sums above.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec13–ec14, Lemma EC.6 and its proof (EC.82)–(EC.83)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Lemma EC.6** (p. ec13). Write the sample Hessian quadratic form as
`uᵀ∇²L(ξ)u = (1/n) ∑ⱼ cⱼ (xⱼᵀu)²` with `cⱼ = f''(rⱼ | xⱼᵀξ) ≥ 0`, and the one of the sub-sample `A`
as `uᵀ∇²L_A(ξ)u = (1/|A|) ∑_{j∈A} cⱼ (xⱼᵀu)²`. If `(κ/(2s))‖u_S‖₁² ≤ uᵀ∇²L_A(ξ)u`, then
`(|A|κ/(2ns))‖u_S‖₁² ≤ uᵀ∇²L(ξ)u`. -/
theorem lemma_EC_6 {d n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (A : Finset (Fin n)) (hA : A.Nonempty) (S : Finset (Fin d)) (κ s : ℝ) (u : Fin d → ℝ)
    (hRE : κ / (2 * s) * l1 (restrictTo S u) ^ 2 ≤ (∑ j ∈ A, c j * (x j ⬝ᵥ u) ^ 2) / A.card) :
    (A.card : ℝ) * κ / (2 * n * s) * l1 (restrictTo S u) ^ 2 ≤
      (∑ j, c j * (x j ⬝ᵥ u) ^ 2) / n := by sorry

end GMCPBandit.Regret
