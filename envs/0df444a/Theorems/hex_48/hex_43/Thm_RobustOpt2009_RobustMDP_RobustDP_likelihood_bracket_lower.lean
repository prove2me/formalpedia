-- Prove2me | Theorems.hex_48.hex_43.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bracket_lower
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_bracket_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:17.357531+00:00
-- url     : https://prove2.me/theorems/4843766f-f502-5953-84b2-a025af52bcbf
-- title:
--   Left end of the likelihood bisection bracket
-- statement:
--   Lower bound on the likelihood divergence of the candidate worst-case distributions near the maximal value.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ attain its maximum at an index $j^\star$, i.e. $v_j\le v_{j^\star}$ for all $j$. For $\mu>v_{j^\star}$ put
--   $$
--   S(\mu)=\sum_k\frac{q_k}{\mu-v_k},\qquad p^\mu_j=\frac{q_j}{S(\mu)\,(\mu-v_j)},\qquad G(\mu)=\sum_jq_j\ln\frac{q_j}{p^\mu_j}.
--   $$
--   Then for every index $j_1$,
--   $$
--   G(\mu)\ \ge\ \ln q_{j^\star}+q_{j_1}\ln\frac{\mu-v_{j_1}}{\mu-v_{j^\star}} .
--   $$
--
--   If $v$ is not constant, choose $j_1$ with $v_{j_1}<v_{j^\star}$. The right-hand side then tends to $+\infty$ as $\mu\downarrow v_{j^\star}$, so every level $\rho$ is exceeded by $G$ for $\mu$ close enough to the maximum. This gives the left end of the bisection bracket for the worst case of the likelihood model (Section 13.2(c)) in the robust recursion (13.3.1).
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model', pp. 347-348; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_bracket_lower {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax j₁ : Fin n) (hmax : ∀ j, v j ≤ v jmax)
    (μ : ℝ) (hμ : v jmax < μ) :
    Real.log (q jmax) + q j₁ * Real.log ((μ - v j₁) / (μ - v jmax)) ≤
      ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ - v k)) * q j / (μ - v j))) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
