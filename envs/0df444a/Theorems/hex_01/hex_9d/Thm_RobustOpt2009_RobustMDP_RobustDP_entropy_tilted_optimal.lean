-- Prove2me | Theorems.hex_01.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilted_optimal
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_tilted_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:51:33.496142+00:00
-- url     : https://prove2.me/theorems/019de6b4-26de-5353-b2a1-dd9c4ba25e90
-- title:
--   Exponentially tilted distribution is the worst case in the entropy model
-- statement:
--   Strong duality and the worst-case distribution for the entropy uncertainty model: the exponentially tilted reference distribution is the worst case.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, let $v\in\mathbb R^n$ be a value vector, and let $\eta>0$. Define the normalizing constant and the exponentially tilted distribution
--   $$
--   Z_\eta=\sum_kq_k\,e^{v_k/\eta},\qquad p^\eta_j=\frac{q_j\,e^{v_j/\eta}}{Z_\eta}.
--   $$
--   If the uncertainty level equals the divergence of the tilted distribution, $\rho=D(p^\eta\|q)$, then $p^\eta$ is a worst-case distribution in the entropy model of Section 13.2(d), and the dual bound is attained:
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ D(p\|q)\le\rho\Big\}=\sum_jp^\eta_jv_j=\eta\rho+\eta\ln Z_\eta .
--   $$
--
--   This solves the inner maximization of the robust Bellman recursion (13.3.1) for the entropy model in closed form. Nature tilts the reference distribution exponentially toward states with high cost-to-go, with the temperature $\eta$ calibrated so that the tilted distribution exhausts the divergence budget $\rho$. It also shows that the one-dimensional dual bound $\inf_{\eta>0}[\eta\rho+\eta\ln Z_\eta]$ is tight.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; inner maximization in recursion (13.3.1) and worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_tilted_optimal {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (η ρ : ℝ) (hη : 0 < η)
    (hρ : ∑ j, (q j * Real.exp (v j / η) / ∑ k, q k * Real.exp (v k / η)) *
      Real.log ((q j * Real.exp (v j / η) / ∑ k, q k * Real.exp (v k / η)) / q j) = ρ) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
      (η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η))) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
