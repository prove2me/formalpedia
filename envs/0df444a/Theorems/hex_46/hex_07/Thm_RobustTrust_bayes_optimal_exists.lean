-- Prove2me | Theorems.hex_46.hex_07.Thm_RobustTrust_bayes_optimal_exists
-- name    : RobustTrust.bayes_optimal_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:03.225395+00:00
-- url     : https://prove2.me/theorems/4607ad78-2a99-5243-87e8-e808d900c56c
-- title:
--   Bayes-optimal private strategies exist
-- statement:
--   Let $D=(\Theta,A,f,u)$ be an admissible decision problem: $\Theta$ and $A\neq\emptyset$ are compact metric spaces, each $f(\cdot\mid\omega)$ is a probability measure on $\Theta$, and $u(a,\omega,\theta)$ is jointly measurable in $(a,\theta)$, continuous in $a$, and has an integrable envelope $\int\sup_a|u(a,\omega,\theta)|\,f(d\theta\mid\omega)<\infty$. Then for every belief $\mu\in\Delta(\Omega)$ there is a private strategy $\hat\sigma^*:\Theta\to\Delta(A)$ that is Bayes-optimal at $\mu$:
--   $$U(\hat\sigma^*,\mu)=\max_{\hat\sigma}U(\hat\sigma,\mu),\qquad U(\hat\sigma,\mu)=\sum_\omega\mu(\omega)\int_\Theta\int_A u(a,\omega,\theta)\,\hat\sigma(da\mid\theta)\,f(d\theta\mid\omega).$$
--
--   In particular the indirect utility $U(\mu)$ is attained, as used throughout the paper (e.g. in Section 3.3 and in the proof of Theorem 3). The paper derives this from the compactness of the set $W$ of feasible payoff profiles (Lemma 2). It also follows directly: with $\rho=\sum_\omega f(\cdot\mid\omega)$, one maximizes $\sum_\omega\mu(\omega)\frac{df(\cdot\mid\omega)}{d\rho}(\theta)\,u(a,\omega,\theta)$ pointwise in $a$ by a measurable selection.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.3, p. 16 (PDF 17) (U(mu) = max over private strategies, attained by Lemma 2, Appendix A.1, p. 43 (PDF 44))

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem bayes_optimal_exists {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (μ : Belief Ω) : ∃ σ : PrivStrat D, IsBayesOptimal D μ σ := by sorry

end RobustTrust
