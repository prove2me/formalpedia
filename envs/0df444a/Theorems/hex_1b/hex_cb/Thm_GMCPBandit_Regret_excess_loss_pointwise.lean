-- Prove2me | Theorems.hex_1b.hex_cb.Thm_GMCPBandit_Regret_excess_loss_pointwise
-- name    : GMCPBandit.Regret.excess_loss_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:05:05.810902+00:00
-- url     : https://prove2.me/theorems/1bcbafb8-4c16-5414-831e-3bdc0a39a10f
-- title:
--   Small excess population loss implies $\delta$-accurate expected rewards $\mathcal P_x$-a.e., uniformly on $B_b$
-- statement:
--   Let $\{g(\cdot\mid\eta)\}$ be the generalized linear reward family of §3, with mean function $\mu(\eta)=\int r\,g(r\mid\eta)\,d\nu(r)$, rewards in $[-R_{\max},R_{\max}]$ and negative log-likelihood $f=-\log g$. Assume:
--
--   1. (A.1) the covariate distribution $\mathcal P_x$ is a finite measure concentrated on a set $\mathcal X$ whose points satisfy $\|x\|_\infty\le x_{\max}$, with $x_{\max}\ge0$ and $b\ge0$;
--   2. (A.5) for $|r|\le R_{\max}$ the map $\eta\mapsto f(r\mid\eta)$ is differentiable with $|f'(r\mid\eta)|\le\sigma$ for $|\eta|\le b\,x_{\max}$.
--
--   Then for every $\delta>0$ there is $\varepsilon>0$ such that, for all $\beta_0,\beta'$ with $\|\beta_0\|_1,\|\beta'\|_1\le b$,
--
--   $$
--   \int\!\!\int\big(f(r\mid x^\top\beta')-f(r\mid x^\top\beta_0)\big)\,g(r\mid x^\top\beta_0)\,d\nu(r)\,d\mathcal P_x(x)<\varepsilon
--   \quad\Longrightarrow\quad
--   \big|\mu(x^\top\beta')-\mu(x^\top\beta_0)\big|\le\delta\ \text{ for }\mathcal P_x\text{-a.e. }x.
--   $$
--
--   The first level of the G-MCP-Bandit keeps the decisions whose random-sample estimate predicts an expected reward within $h/2$ of the best. The proof of Theorem 1 needs these predictions to be $h/4$-accurate at the arriving covariate for every decision, including the decisions of $\mathcal K_s$, for which A.4 gives no restricted eigenvalue. This lemma provides that accuracy from a small excess population loss, which the basic inequality (EC.88) and a uniform law of large numbers deliver without any curvature condition. The threshold $\varepsilon$ depends only on $\delta$, $\mathcal P_x$, $x_{\max}$, $b$, $\sigma$ and $R_{\max}$, not on the estimate.
--
--   **Formalization Note** The proof combines `excess_loss_mean_l2` (average squared error at most $4R_{\max}^2$ times the excess loss) with `l2_small_pointwise`. The modulus of continuity in $x$ comes from the Hölder bound $|\mu(\eta)-\mu(\eta')|\le\sqrt{4R_{\max}^2|\sigma||\eta-\eta'|}$, a consequence of `glm_mean_sq_le_kl`, applied to covariates clamped to the box $\|x\|_\infty\le x_{\max}$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 8, A.1; p. 10, A.5; p. 14, first level of the G-MCP-Bandit (shortlist within h/2 by β^random); proof of Theorem 1 (pp. 15, ec5–ec7), accuracy of the random-sample estimates

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Accuracy of the predicted expected reward from a small excess loss** (A.1, A.5). For every
`δ > 0` there is `ε > 0` such that, for all `β₀, β'` in the `ℓ₁`-ball `B_b`, if the excess population
loss of `β'` (data generated with `β₀`) is below `ε`, then
`|μ(xᵀβ') − μ(xᵀβ₀)| ≤ δ` for `𝒫_x`-almost every `x`. -/
theorem excess_loss_pointwise {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX]
    (𝒳 : Set (Fin d → ℝ)) (hPX : PX 𝒳ᶜ = 0) (xmax b : ℝ) (hxmax : 0 ≤ xmax) (hb : 0 ≤ b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β0 β' : Fin d → ℝ, l1 β0 ≤ b → l1 β' ≤ b →
      ∫ x, (∫ r, (negLogDens g r (x ⬝ᵥ β') - negLogDens g r (x ⬝ᵥ β0)) *
        g r (x ⬝ᵥ β0) ∂ν) ∂PX < ε →
      PX {x | δ < |meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)|} = 0 := by sorry

end GMCPBandit.Regret
