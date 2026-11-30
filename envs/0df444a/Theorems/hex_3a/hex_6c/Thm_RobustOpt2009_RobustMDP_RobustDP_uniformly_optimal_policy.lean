-- Prove2me | Theorems.hex_3a.hex_6c.Thm_RobustOpt2009_RobustMDP_RobustDP_uniformly_optimal_policy
-- name    : RobustOpt2009.RobustMDP.RobustDP.uniformly_optimal_policy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:32.970181+00:00
-- url     : https://prove2.me/theorems/3a6cb907-e29d-5d29-9df2-6684d25306b2
-- title:
--   Robust value = pointwise min of worst-case values, attained by one uniformly optimal strategy
-- statement:
--   The robust value function of Theorem 13.3.1 is the pointwise minimum of the worst-case value functions (13.3.4) over all control strategies, and a single strategy attains this minimum at every stage and every state simultaneously.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$. Let $v^*$ be the robust value function of (13.3.1), and for a control strategy $u$ let $v^u$ be its worst-case value function from (13.3.4). Then:
--
--   1. for every stage $t$ and state $i$,
--   $$
--   v^*_t(i)=\min_{u}v^u_t(i),
--   $$
--   and the minimum is attained;
--   2. there is one strategy $u^*$ with $v^{u^*}_t(i)=v^*_t(i)$ for all $t$ and $i$.
--
--   A strategy that is optimal for one starting time and state is not chosen per starting point: the strategy $u^*$ of (13.3.2) is optimal from every time and every state. This is the uniform (subgame-perfect) optimality behind the backward-recursion construction in Theorem 13.3.1.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: recursion (13.3.1), optimal policy (13.3.2) and the worst-case value recursion (13.3.4), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem uniformly_optimal_policy {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) :
    (∀ (t : ℕ) (i : Fin n),
      IsLeast (Set.range fun u : Robust.Control n m N => Robust.policyValue M u t i)
        (Robust.robustValue M t i)) ∧
    ∃ u : Robust.Control n m N, ∀ (t : ℕ) (i : Fin n),
      Robust.policyValue M u t i = Robust.robustValue M t i := by sorry

end RobustOpt2009.RobustMDP.RobustDP
