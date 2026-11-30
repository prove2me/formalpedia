-- Prove2me | Theorems.hex_15.hex_6a.Thm_RobustOpt2009_RobustMDP_RobustDP_value_span_bound
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_span_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:06:56.246295+00:00
-- url     : https://prove2.me/theorems/156a152e-0c35-50b0-a50a-ad0078ee6d47
-- title:
--   Span bound for the robust value function
-- statement:
--   An a priori bound on the span (oscillation across states) of the robust value function.
--
--   Let $M$ be a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions, horizon $N$, stage costs $c_t(i,a)$, terminal cost $c_N$ and rectangular uncertainty sets $\mathcal P_t(i,a)\subseteq\Delta_n$. Suppose that for a common action, the stage costs at any two states differ by at most $C_s$, and the terminal costs differ by at most $T_s$:
--   $$
--   |c_t(i,a)-c_t(k,a)|\le C_s,\qquad |c_N(i)-c_N(k)|\le T_s .
--   $$
--   Then the robust value function $v^*$ of (13.3.1) satisfies
--   $$
--   |v^*_t(i)-v^*_t(k)|\ \le\ T_s+(N-t)^+\,C_s\qquad\text{for all } t,\ i,\ k .
--   $$
--
--   The span of the cost-to-go is the quantity that governs how sensitive the robust Bellman recursion is to the uncertainty sets: perturbing the sets by $\delta$ in $\ell_1$ changes the values by at most $\delta/2$ times the span per stage. This bound makes that sensitivity estimate fully explicit in terms of the cost data.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_span_bound {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) (Cs Ts : ℝ)
    (hc : ∀ t i k a, |M.cost t i a - M.cost t k a| ≤ Cs)
    (hT : ∀ i k, |M.terminal i - M.terminal k| ≤ Ts) :
    ∀ (t : ℕ) (i k : Fin n),
      |Robust.robustValue M t i - Robust.robustValue M t k| ≤ Ts + ((N - t : ℕ) : ℝ) * Cs := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
