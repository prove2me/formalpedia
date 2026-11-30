-- Prove2me | Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value
-- name    : RobustOpt2009.RobustMDP.RobustDP.robust_value_vs_policy_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:15.69837+00:00
-- url     : https://prove2.me/theorems/0d3599c9-bc57-4875-8f49-36bd1eea94eb
-- title:
--   Robust Bellman values versus policy values
-- statement:
--   In the finite-horizon robust model with a nonempty finite action set, let $v$ be given by the robust recursion (13.3.1),
--   $$v_N=c_N,\qquad v_t(i)=\min_{a}\Big[c_t(i,a)+\max_{p\in P^a_{ti}}\sum_j p(j)v_{t+1}(j)\Big],$$
--   and, for a control $u$, let $v^u$ be given by the policy recursion (13.3.4). Then:
--
--   1. $v_t(i)\le v^u_t(i)$ for every control $u$, every stage $t$ and every state $i$.
--   2. If $u$ is greedy, that is, $u_t(i)$ attains the minimum in (13.3.1) as in (13.3.2), then $v^u_t=v_t$ for every $t$.
--   3. A greedy control exists.
--
--   This is the backward-induction core of the robust Dynamic Programming theorem: the robust values bound every policy's worst-case values from below, with equality for the greedy rule.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Theorem 13.3.1, recursions (13.3.1), (13.3.2), (13.3.4) and its backward-induction proof, pp. 350-351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robust_value_vs_policy_value {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) :
    (∀ (u : Robust.Control n m N) (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.policyValue M u t i) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      ∀ t : ℕ, Robust.policyValue M u t = Robust.robustValue M t) ∧
    (∃ u : Robust.Control n m N, Robust.Greedy M u) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
