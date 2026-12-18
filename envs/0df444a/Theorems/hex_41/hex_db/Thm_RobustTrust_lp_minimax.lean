-- Prove2me | Theorems.hex_41.hex_db.Thm_RobustTrust_lp_minimax
-- name    : RobustTrust.lp_minimax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:48.556468+00:00
-- url     : https://prove2.me/theorems/41dbad4c-71fd-5a76-878f-c7a591c77d76
-- title:
--   Section 5.1: LP duality, saddle point and complementary slackness for (P)/(D)
-- statement:
--   This is the linear-programming duality step of Section 5.1 (finite types, actions and messages).
--
--   Let $\Theta$ and $A$ be finite with $A\neq\emptyset$, let $M=\{\mu_1,\dots,\mu_I\}$ with weights $\tau_i>0$, $\sum_i\tau_i=1$, and let $\alpha\in(0,1)$. Write $u_{i\theta a}=\sum_\omega \mu_i(\omega)f(\theta\mid\omega)u(a,\omega,\theta)$ and $a_{ij}(\sigma)=\sum_{\theta,a}u_{i\theta a}\sigma_{j\theta a}$. Consider the primal program
--
--   $$\text{(P)}\quad \max_{\sigma,U}\ \sum_i\tau_i\big[\alpha\, a_{ii}(\sigma)+(1-\alpha)U_i\big]\quad\text{s.t. } \sigma_{j\theta\cdot}\in\Delta(A),\ U_i\le a_{ij}(\sigma)\ \forall i,j,$$
--
--   its dual
--
--   $$\text{(D)}\quad \min_{\beta,\bar U}\ \sum_{j,\theta}\bar U_{j\theta}\quad\text{s.t. } \beta_{i\cdot}\in\Delta(M),\ \bar U_{j\theta}\ge c_{j\theta a}(\beta):=\sum_i\tau_i\big[\alpha 1_{i=j}+(1-\alpha)\beta_{ij}\big]u_{i\theta a}\ \forall j,\theta,a,$$
--
--   and the game payoff $L(\sigma,\beta)=\sum_i\tau_i\big[\alpha a_{ii}(\sigma)+(1-\alpha)\sum_j\beta_{ij}a_{ij}(\sigma)\big]$. Then:
--
--   1. the values of (P) and (D) are equal, and both programs have optimal solutions;
--   2. for every optimal $(\sigma^*,U^*)$ of (P) and every optimal $(\beta^*,\bar U^*)$ of (D): the primal objective at $(\sigma^*,U^*)$ equals the common value, $L(\sigma^*,\beta^*)$ equals it as well, and $(\sigma^*,\beta^*)$ is a saddle point, $L(\sigma,\beta^*)\le L(\sigma^*,\beta^*)\le L(\sigma^*,\beta)$ for all strategy matrices $\sigma$ and reporting matrices $\beta$;
--   3. each guarantee is attained, $U^*_i=a_{ij}(\sigma^*)$ for some $j$ (so $U^*_i=\min_j a_{ij}(\sigma^*)$);
--   4. (complementary slackness) for every $j$, the block $\sigma^*_{j\cdot\cdot}$ maximizes $\sum_{\theta,a}c_{j\theta a}(\beta^*)x_{\theta a}$ over all stochastic matrices $x\in\Delta(A)^\Theta$.
--
--   Item 4 is the statement that the private strategy prescribed after $\mu_j$ is Bayes-optimal at the interim belief $\hat\mu_j$ of equation (10), since $c_{j\theta a}(\beta^*)$ is proportional to the $\hat\mu_j$-expected payoff of action $a$ for type $\theta$.
--
--   **Formalization Note.** Stated with the platform definitions `lpPrimalValue`, `lpDualValue`, `IsPrimalOptimal`, `IsDualOptimal`, `lpGamePayoff`, `uCoef` of `Def_RobustTrust_LP`; no admissibility of the decision problem is needed beyond $A\neq\emptyset$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 5.1, pp. 31-33 (PDF 32-34): programs (P), (D), 'standard linear-programming duality', saddle point, complementary slackness before eq. (10)

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem lp_minimax {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    [Nonempty D.A] {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hτ : ∀ i, 0 < τw i)
    (hτ1 : ∑ i, τw i = 1) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        primalObj D μs τw α σv Uv = lpPrimalValue D μs τw α ∧
        lpGamePayoff D μs τw α σv βv = lpPrimalValue D μs τw α ∧
        (∀ σv', IsStrategyMatrix D σv' →
          lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
        (∀ βv', IsReportMatrix βv' →
          lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ i, ∃ j, Uv i = ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a) ∧
        ∀ (j : Fin I) (x : D.Θ → D.A → ℝ), (∀ θ, ∑ a, x θ a = 1) → (∀ θ a, 0 ≤ x θ a) →
          ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * x θ a ≤
            ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
              uCoef D μs i θ a) * σv j θ a := by sorry

end RobustTrust
