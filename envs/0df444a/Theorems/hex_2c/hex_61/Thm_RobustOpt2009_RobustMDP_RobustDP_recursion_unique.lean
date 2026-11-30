-- Prove2me | Theorems.hex_2c.hex_61.Thm_RobustOpt2009_RobustMDP_RobustDP_recursion_unique
-- name    : RobustOpt2009.RobustMDP.RobustDP.recursion_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:32.616666+00:00
-- url     : https://prove2.me/theorems/2c61f3ec-3751-544c-8c93-8e8f9fd4c927
-- title:
--   Uniqueness: any solution of the robust Bellman recursions (13.3.1)/(13.3.4) is the value function
-- statement:
--   The backward recursions (13.3.1) and (13.3.4), with their terminal conditions, have unique solutions. Any table of numbers satisfying one of them is the corresponding robust or worst-case value function. This is the sense in which Theorem 13.3.1 says the robust counterpart "can be solved via the backward recursion".
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m$ actions, horizon $N$, costs $c_t(i,a)$, terminal costs $c_N$ and uncertainty sets $\mathcal P_t(i,a)$. Write $Q_t(i,a;w)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)w(j)$.
--
--   1. If $w_t\in\mathbb R^n$ satisfies $w_t=c_N$ for $t\ge N$ and
--   $$
--   w_t(i)=\min_aQ_t(i,a;w_{t+1})\qquad(t<N),
--   $$
--   then $w_t=v^*_t$ for all $t$, where $v^*$ is the robust value function of (13.3.1).
--   2. If $u$ is a control strategy and $w_t$ satisfies $w_t=c_N$ for $t\ge N$ and
--   $$
--   w_t(i)=Q_t(i,u_t(i);w_{t+1})\qquad(t<N),
--   $$
--   then $w_t=v^u_t$ for all $t$, where $v^u$ is the worst-case value function (13.3.4) of $u$.
--
--   So the value functions in Theorem 13.3.1 are determined by their recursions alone. Any algorithm that runs the backward recursion stage by stage computes exactly these values.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: backward recursion (13.3.1) initialized by v_N = c_N, and the worst-case recursion (13.3.4) for a given strategy, pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem recursion_unique {n m N : ℕ} (M : Robust.Model n m N) :
    (∀ w : ℕ → Fin n → ℝ, (∀ t, N ≤ t → w t = M.terminal) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i = ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) →
      ∀ t, w t = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (w : ℕ → Fin n → ℝ), (∀ t, N ≤ t → w t = M.terminal) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i = Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))) →
      ∀ t, w t = Robust.policyValue M u t) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
