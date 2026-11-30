-- Prove2me | Theorems.hex_20.hex_d2.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_weak_duality
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:42.588849+00:00
-- url     : https://prove2.me/theorems/20d281b0-a533-587e-9cb5-fcdea3d25454
-- title:
--   Dual bound for the worst-case expectation over a KL (entropy) uncertainty set
-- statement:
--   A dual upper bound for the inner maximization in the robust Bellman recursion under the entropy (Kullback–Leibler) uncertainty model.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, let $\rho\in\mathbb R$, and consider the entropy model (d) of Section 13.2:
--   $$
--   \mathcal P(\rho)=\Big\{p\in\Delta_n:\ D(p\|q)=\sum_{j=1}^np_j\ln\frac{p_j}{q_j}\le\rho\Big\}.
--   $$
--   For every value vector $v\in\mathbb R^n$, every $\eta>0$, and every $p\in\mathcal P(\rho)$,
--   $$
--   \sum_jp_jv_j\ \le\ \eta\rho+\eta\ln\Big(\sum_{j=1}^nq_j\,e^{v_j/\eta}\Big).
--   $$
--   Consequently
--   $$
--   \max_{p\in\mathcal P(\rho)}p^Tv\ \le\ \inf_{\eta>0}\Big[\eta\rho+\eta\ln\sum_jq_je^{v_j/\eta}\Big].
--   $$
--
--   Each step of the robust Bellman recursion (13.3.1) requires maximizing the linear form $p\mapsto p^Tv_{t+1}$ over the uncertainty sets. For the entropy model, this bound replaces the $n$-dimensional maximization by a one-dimensional convex minimization over the scalar $\eta$. Every fixed $\eta$ gives a valid conservative (upper) estimate of the worst-case expected cost-to-go.
--
--   **Formalization Note** The convention $0\ln 0=0$ is built into Lean's `Real.log` (with $\ln 0=0$).
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model' P(rho) = {p in Delta_n : D(p||q) <= rho}, p. 348; inner maximization in recursion (13.3.1), p. 349; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_weak_duality {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ η : ℝ) (hη : 0 < η) (v : Fin n → ℝ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ},
      ∑ j, p j * v j ≤ η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
