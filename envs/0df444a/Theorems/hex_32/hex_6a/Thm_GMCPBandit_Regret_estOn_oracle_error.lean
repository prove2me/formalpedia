-- Prove2me | Theorems.hex_32.hex_6a.Thm_GMCPBandit_Regret_estOn_oracle_error
-- name    : GMCPBandit.Regret.estOn_oracle_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:24:47.726121+00:00
-- url     : https://prove2.me/theorems/326afda8-f98a-5fe3-bd99-43e15f6ab91d
-- title:
--   Oracle error bound for the 2sWL estimate on a sample set from Hessian curvature
-- statement:
--   Let $W$ be a nonempty finite set of rounds with samples $(x_s,y_s)$, $|y_s|\le R_{\max}$, and let $\widehat\beta$ be the 2-step weighted Lasso estimate on these samples (parameters $\lambda>0$, $a$; the selection rule minimizes (3) over $B_b$). Assume that for $|r|\le R_{\max}$ the loss $\eta\mapsto f(r\mid\eta)=-\log g(r\mid\eta)$ is smooth and convex. Let $\beta^*$ be supported on $S$ with $\|\beta^*\|_1\le b$, and let $c>0$ and $\gamma\ge0$ satisfy:
--
--   1. $ca\ge15$;
--   2. **(score)** for every coordinate $i$, $\Big|\frac1{|W|}\sum_{s\in W}f'(y_s\mid x_s^\top\beta^*)\,x_{s,i}\Big|\le\gamma\le\lambda/4$;
--   3. **(beta-min)** $|\beta^*_j|\ge(5/c+a)\lambda$ for $j\in S$;
--   4. **(curvature)** for every $\xi\in B_b$ and every cone vector $u$ ($\|u_{S^c}\|_1\le3\|u_S\|_1$),
--   $$2c\,\|u_S\|_1^2\le\frac1{|W|}\sum_{s\in W}f''(y_s\mid x_s^\top\xi)\,(x_s^\top u)^2.$$
--
--   Then
--   $$
--   \big\|\widehat\beta-\beta^*\big\|_1\le\frac{4\gamma}c.
--   $$
--
--   This is the deterministic core of the analysis of the whole-sample estimator $\beta^{\rm whole}_k(t)$ of the G-MCP-Bandit. The curvature condition 4 comes from `whole_curvature_transfer` and the i.i.d. covariates. The score condition comes from the martingale bound `whole_sample_score_bound`, which gives $\gamma=O(t^{-1/2})$. The beta-min condition holds once $\lambda_2(t)$ is small. The result is an $\ell_1$ error of order $t^{-1/2}$ without logarithmic factor, which yields the $\log T$ regret of Theorem 1.
--
--   **Formalization Note** The Bregman lower bound comes from `glm_loss_taylor_lower` (Hessian curvature along the segment from $\beta^*$ to $\beta'$, which stays in $B_b$), the subgradient inequality from convexity (`glm_loss_subgradient`), and the conclusion from `two_step_oracle_error`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 12, Proposition 1 (2sWL oracle property); p. 19, Proposition 6 and its proof (pp. ec4–ec5), whole-sample estimator; p. ec26, proof of Lemma EC.7, (EC.88)–(EC.96)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Oracle error of the 2sWL estimate on the samples of a set of rounds** (Proposition 1 and the
whole-sample analysis behind Proposition 6, deterministic form). If the sample Hessian of the GLM loss
over `W` has curvature `2c` on the cone at every point of `B_b`, the score at the true `β` is at most
`γ ≤ λ/4` in every coordinate, `ca ≥ 15` and `β_min ≥ (5/c + a)λ`, then
`‖2sWL(W) − β‖₁ ≤ 4γ/c`. -/
theorem estOn_oracle_error {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (W : Finset ℕ) (hW : W.Nonempty) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (hy : ∀ s ∈ W, y s ∈ Set.Icc (-Rmax) Rmax) (S : Finset (Fin d)) (βs : Fin d → ℝ)
    (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0) (lam a c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (hca : 15 ≤ c * a) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ i, |(∑ s ∈ W, deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i) / W.card| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|)
    (hQ : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      2 * c * l1 (restrictTo S u) ^ 2 ≤
        (∑ s ∈ W, iteratedDeriv 2 (fun η => negLogDens g (y s) η) (x s ⬝ᵥ ξ) * (x s ⬝ᵥ u) ^ 2) /
          W.card) :
    l1 (estOn sel lam a W x y - βs) ≤ 4 * γ / c := by sorry

end GMCPBandit.Regret
