-- Prove2me | Theorems.hex_3e.hex_ba.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_strong_duality
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_strong_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:20.830836+00:00
-- url     : https://prove2.me/theorems/3ebac583-d172-5aea-84ff-3c487542fdb3
-- title:
--   Strong duality for the likelihood uncertainty model
-- statement:
--   Strong duality, with attained optima on both sides, for the worst-case expectation over the likelihood uncertainty model.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, let $v\in\mathbb R^n$, and let $\rho\in\mathbb R$. For $\eta>0$ and $\mu>\max_jv_j$ define the dual function
--   $$
--   \psi(\eta,\mu)=\mu+\eta(\rho-1)+\eta\sum_jq_j\ln\frac{\eta}{\mu-v_j}.
--   $$
--   With $S(\mu)=\sum_kq_k/(\mu-v_k)$ and $G(\mu)=\sum_jq_j\ln\big(q_j(\mu-v_j)S(\mu)/q_j\big)$, assume there is a bracket $\mu_1\le\mu_2$ with $v_j<\mu_1$ for all $j$ and $G(\mu_2)\le\rho\le G(\mu_1)$. Then there are $\eta^\star>0$ and $\mu^\star>\max_jv_j$ with
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ p>0,\ \sum_jq_j\ln\frac{q_j}{p_j}\le\rho\Big\}=\psi(\eta^\star,\mu^\star)=\min_{\eta>0,\ \mu>\max_j v_j}\psi(\eta,\mu).
--   $$
--
--   For the likelihood model of Section 13.2(c), the inner maximization of the robust Bellman recursion (13.3.1) therefore equals a two-variable minimization with an attained minimizer. This is the tractability statement of Section 13.3.1 for this model.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model', pp. 347-348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_strong_duality {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (μ₁ μ₂ ρ : ℝ) (hμ : ∀ j, v j < μ₁) (h12 : μ₁ ≤ μ₂)
    (hlo : ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₂ - v k)) * q j / (μ₂ - v j))) ≤ ρ)
    (hhi : ρ ≤ ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₁ - v k)) * q j / (μ₁ - v j)))) :
    ∃ η > 0, ∃ μ, (∀ j, v j < μ) ∧
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j))) ∧
      ∀ η' > 0, ∀ μ', (∀ j, v j < μ') →
        μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j)) ≤
          μ' + η' * (ρ - 1) + η' * ∑ j, q j * Real.log (η' / (μ' - v j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
