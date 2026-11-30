-- Prove2me | Theorems.hex_2d.hex_6e.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_iteration_tail
-- name    : RobustOpt2009.RobustMDP.RobustDP.policy_iteration_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:06:32.63613+00:00
-- url     : https://prove2.me/theorems/2d6e143a-66d7-56b8-b436-7b62bb034bd0
-- title:
--   Robust policy iteration: each greedy step extends the optimal tail by one stage
-- statement:
--   Robust policy iteration on a finite horizon gains at least one optimal stage per improvement step. Starting from any strategy, it therefore reaches a robust-optimal strategy after at most $N$ steps.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, and write $Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j)$. Let $u$ be a strategy whose worst-case values (13.3.4) are already optimal after stage $s$:
--
--   $$
--   v^u_t=v^*_t\qquad\text{for all } t>s.
--   $$
--
--   Let $u'$ be greedy with respect to $v^u$, that is, $Q_t(i,u'_t(i);v^u_{t+1})\le Q_t(i,a;v^u_{t+1})$ for all $t<N$, $i$ and $a$. Then
--
--   $$
--   v^{u'}_t=v^*_t\qquad\text{for all } t\ge s.
--   $$
--
--   Every strategy satisfies the hypothesis with $s=N$, since all values agree with the terminal cost from stage $N$ on. Applying the lemma $N$ times shows that $N$ improvement steps from an arbitrary strategy yield a strategy with $v^u=v^*$ at every stage. On a finite horizon, policy iteration thus reproduces the backward recursion of Theorem 13.3.1.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: backward recursion (13.3.1), greedy rule (13.3.2) and worst-case evaluation (13.3.4), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policy_iteration_tail {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u u' : Robust.Control n m N) (s : ℕ)
    (hs : ∀ t : ℕ, s < t → Robust.policyValue M u t = Robust.robustValue M t)
    (hu' : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u' t i) (Robust.policyValue M u (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.policyValue M u (t.val + 1))) :
    ∀ t : ℕ, s ≤ t → Robust.policyValue M u' t = Robust.robustValue M t := by sorry

end RobustOpt2009.RobustMDP.RobustDP
