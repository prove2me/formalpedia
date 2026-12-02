-- Prove2me | Theorems.hex_23.hex_7c.Thm_GMCPBandit_Regret_glm_mean_sq_le_kl
-- name    : GMCPBandit.Regret.glm_mean_sq_le_kl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:49.433796+00:00
-- url     : https://prove2.me/theorems/237cd455-fbc6-53f2-909d-12b365ac3934
-- title:
--   GLM mean gap bounded by the Kullback–Leibler divergence: $(\mu(\eta)-\mu(\eta'))^2\le4R_{\max}^2\,\mathrm{KL}$
-- statement:
--   Let $\{G(\cdot\mid\eta)\}_{\eta\in\mathbb R}$ be the generalized linear reward family of §3: $G(\cdot\mid\eta)$ has density $g(r\mid\eta)>0$ with respect to a base measure $\nu$ concentrated on $[-R_{\max},R_{\max}]$, with mean $\mu(\eta)=\int r\,g(r\mid\eta)\,d\nu(r)$ and negative log-likelihood $f(r\mid\eta)=-\log g(r\mid\eta)$. Suppose that for every $r\in[-R_{\max},R_{\max}]$ the map $\eta\mapsto f(r\mid\eta)$ is differentiable with $|f'(r\mid\eta)|\le\sigma$ whenever $|\eta|\le B$. Then for all $\eta,\eta'$ with $|\eta|,|\eta'|\le B$,
--
--   $$
--   \big(\mu(\eta)-\mu(\eta')\big)^2\ \le\ 4R_{\max}^2\int\big(f(r\mid\eta')-f(r\mid\eta)\big)\,g(r\mid\eta)\,d\nu(r)
--   =4R_{\max}^2\,\mathrm{KL}\big(G(\cdot\mid\eta)\,\big\|\,G(\cdot\mid\eta')\big).
--   $$
--
--   The right side is the excess expected loss $\mathbb E_\eta[f(R\mid\eta')]-\mathbb E_\eta[f(R\mid\eta)]$ of the wrong predictor $\eta'$ when the reward is drawn at the true predictor $\eta$. The lemma is a Pinsker-type inequality for the family. It shows that the expected reward $\mathbb E[R_k\mid x,\beta]=\mu(x^\top\beta)$ is identified by the likelihood: a predictor with small excess expected loss also has a small expected-reward gap. In the regret analysis it turns a bound on the excess loss of an estimator (the quantity controlled by the loss-based arguments behind Propositions 3–6) into a bound on the expected-reward error, uniformly over the bounded set of predictors $|x^\top\beta|\le b\,x_{\max}$.
--
--   **Formalization Note** The proof bounds $|\mu(\eta)-\mu(\eta')|$ by the squared Hellinger distance $H=\int(\sqrt{g(\cdot\mid\eta)}-\sqrt{g(\cdot\mid\eta')})^2d\nu$ through $|a^2-a'^2|\le\frac\varepsilon2(a-a')^2+\frac1\varepsilon(a^2+a'^2)$ and optimizes over $\varepsilon>0$. It also uses $H\le\mathrm{KL}$, which follows from $\log y\le y-1$. The derivative bound only ensures that the KL integrand is integrable.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. 6–7, §3 (GLM reward family, E[R_k | x, β_k] = ∫ r dG(r | xᵀβ_k), negative log-likelihood f), A.5 (p. 10, bounded f'); used for the consistency of the MCP estimators in Proposition 3 (p. 12) and the regret decomposition in the proof of Theorem 1

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Mean identifiability from the likelihood** for the GLM reward family of §3 (p. 6–7):
`(μ(η) − μ(η'))² ≤ 4 R_max² · ∫ (f(r|η') − f(r|η)) g(r|η) dν`, where `f = −log g` and the right side is
`4 R_max²` times the Kullback–Leibler divergence of `G(·|η')` from `G(·|η)`. It converts an excess
expected loss bound (the quantity controlled for the MCP estimators) into a bound on the expected
reward gap. -/
theorem glm_mean_sq_le_kl (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (η η' : ℝ) (hη : |η| ≤ B) (hη' : |η'| ≤ B) :
    (meanFn ν g η - meanFn ν g η') ^ 2 ≤
      4 * Rmax ^ 2 * ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν := by sorry

end GMCPBandit.Regret
