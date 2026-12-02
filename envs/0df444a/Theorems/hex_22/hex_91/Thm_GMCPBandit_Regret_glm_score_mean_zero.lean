-- Prove2me | Theorems.hex_22.hex_91.Thm_GMCPBandit_Regret_glm_score_mean_zero
-- name    : GMCPBandit.Regret.glm_score_mean_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:03:26.914154+00:00
-- url     : https://prove2.me/theorems/2291ccb4-e136-57c6-b4a6-2aa87b8d54ca
-- title:
--   Score identity: $\mathbb E[f'(R\mid\eta)]=\int f'(r\mid\eta)\,g(r\mid\eta)\,d\nu(r)=0$ for $|\eta|\le B$
-- statement:
--   Let $\nu$ be a measure on $\mathbb R$ concentrated on $[-R_{\max},R_{\max}]$ and $g(r\mid\eta)$ a jointly measurable density, positive on $[-R_{\max},R_{\max}]$, integrable and normalized, $\int g(r\mid\eta)\,d\nu(r)=1$, for every $\eta\in\mathbb R$ (the reward family of §3). Let $f(r\mid\eta)=-\log g(r\mid\eta)$, let $B>0$ and $\sigma\in\mathbb R$, and suppose that for every $r\in[-R_{\max},R_{\max}]$ the map $\eta\mapsto f(r\mid\eta)$ is smooth with
--   $$|f'(r\mid\eta)|\le\sigma\qquad(|\eta|\le B).$$
--   Then for every $\eta$ with $|\eta|\le B$,
--   $$\mathbb E_{R\sim g(\cdot\mid\eta)\nu}\big[f'(R\mid\eta)\big]=\int f'(r\mid\eta)\,g(r\mid\eta)\,d\nu(r)=0 .$$
--
--   This is the fact $\mathbb E[f'(r_j\mid x_j^\top\beta^{true})]=0$ used in (EC.63): the score of the GLM at the true linear predictor has mean zero, so the gradient $\nabla L(\beta^{true})$ of the negative log-likelihood is a centred average. Its Hoeffding concentration gives the event $E_0$ of Lemma EC.7. A.5 provides the hypotheses with $B=bx_{\max}$.
--
--   **Formalization Note** $f'$ is `deriv` of $\eta\mapsto f(r\mid\eta)$. The statement includes the endpoints $|\eta|=B$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec10, proof of Lemma EC.2, before (EC.63): E[f'(r_j | x_j^T β^true)] = 0 (under A.1, A.5)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory Filter Topology

namespace GMCPBandit.Regret

/-- **Score identity** used at (EC.63), p. ec10 (`𝔼[f'(r_j | x_jᵀβ^true)] = 0`). For a GLM reward family
whose negative log-density `η ↦ f(r | η)` is smooth with `|f'(r | η)| ≤ σ` for `|η| ≤ B` (`B > 0`),
`∫ f'(r | η) g(r | η) dν(r) = 0` for every `|η| ≤ B`. -/
theorem glm_score_mean_zero (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ) (hB : 0 < B)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ) :
    ∀ η : ℝ, |η| ≤ B → ∫ r, deriv (fun η => negLogDens g r η) η * g r η ∂ν = 0 := by sorry

end GMCPBandit.Regret
