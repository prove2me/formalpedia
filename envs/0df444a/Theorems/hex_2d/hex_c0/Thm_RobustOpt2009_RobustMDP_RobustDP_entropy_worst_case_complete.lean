-- Prove2me | Theorems.hex_2d.hex_c0.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_worst_case_complete
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_worst_case_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:20.303002+00:00
-- url     : https://prove2.me/theorems/2dc06d13-96fe-5276-880b-3ae830821a98
-- title:
--   Complete worst-case description for the entropy model
-- statement:
--   Complete description of nature's worst case in the entropy uncertainty model.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, let $v\in\mathbb R^n$ attain its maximum $b=v_{j^\star}$, and let $Q^\star=\sum_{j:\,v_j=b}q_j$. For $\rho\ge0$ consider the worst-case expectation
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ \sum_jp_j\ln\frac{p_j}{q_j}\le\rho\Big\}.
--   $$
--   Then:
--
--   1. If $\rho\ge-\ln Q^\star$, the maximum equals $b=\max_jv_j$.
--   2. If $\rho<-\ln Q^\star$, there is $\beta\ge0$ such that the maximum is attained by the tilted distribution $p^\beta_j=q_je^{\beta v_j}/\sum_kq_ke^{\beta v_k}$, i.e. it equals $\sum_jp^\beta_jv_j$.
--
--   This solves, for every uncertainty level, the inner maximization performed at each step of the robust Bellman recursion (13.3.1) when the transition rows range over the entropy model of Section 13.2(d). It is the explicit form of the worst-case nature rule (13.3.3) for this model.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_worst_case_complete {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (-Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) ≤ ρ →
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}) (v jmax)) ∧
    (ρ < -Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) →
      ∃ β, 0 ≤ β ∧ IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) * v j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
