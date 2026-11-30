-- Prove2me | Theorems.hex_38.hex_4c.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_iteration_stop
-- name    : RobustOpt2009.RobustMDP.RobustDP.policy_iteration_stop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:52:00.772749+00:00
-- url     : https://prove2.me/theorems/384c9eba-54d6-518f-a73b-c898e4ffd278
-- title:
--   Robust policy iteration stops at an optimal strategy: self-greedy ⇒ $v^u=v^*$
-- statement:
--   Stopping criterion for robust policy iteration: a strategy that cannot be improved by a greedy step with respect to its own worst-case value function is optimal for the robust counterpart.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, and write $Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j)$. Let $u$ be a control strategy with worst-case value function $v^u$ from (13.3.4). Suppose $u$ is greedy with respect to $v^u$:
--
--   $$
--   Q_t\big(i,u_t(i);v^u_{t+1}\big)\le Q_t\big(i,a;v^u_{t+1}\big)\qquad\text{for all } t<N,\ i,\ a.
--   $$
--
--   Then $v^u_t=v^*_t$ for every stage $t$, where $v^*$ is the robust value function of (13.3.1). Hence $u$ is an optimal robust strategy.
--
--   Together with the policy improvement step, this gives the robust analogue of policy iteration on a finite horizon. If an improvement step changes nothing, the current strategy already attains the value of Theorem 13.3.1.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: recursions (13.3.1), (13.3.4) and optimal-policy rule (13.3.2), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policy_iteration_stop {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N)
    (hu : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u t i) (Robust.policyValue M u (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.policyValue M u (t.val + 1))) :
    ∀ t : ℕ, Robust.policyValue M u t = Robust.robustValue M t := by sorry

end RobustOpt2009.RobustMDP.RobustDP
