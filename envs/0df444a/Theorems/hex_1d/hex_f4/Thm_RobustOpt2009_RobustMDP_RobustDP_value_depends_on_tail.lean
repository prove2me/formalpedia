-- Prove2me | Theorems.hex_1d.hex_f4.Thm_RobustOpt2009_RobustMDP_RobustDP_value_depends_on_tail
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_depends_on_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:33:55.732993+00:00
-- url     : https://prove2.me/theorems/1df4a7db-a332-4808-8f9e-0864a12f720d
-- title:
--   Robust and worst-case values from stage s depend only on data from stage s on
-- statement:
--   The robust value $v^*_t$ of Theorem 13.3.1 depends only on the data of the remaining horizon $t,t+1,\dots,N-1$ and on the terminal cost. Likewise, the worst-case value $v^u_t$ of a strategy depends only on the strategy's decisions from time $t$ on.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. Fix a stage $s$. Suppose the two models have the same terminal cost, and for all stages $t\ge s$, all states $i$ and actions $a$:
--
--   $$
--   c_t(i,a)=c'_t(i,a),\qquad\mathcal P_t(i,a)=\mathcal P'_t(i,a).
--   $$
--
--   Then:
--
--   1. $v^*_t(M)=v^*_t(M')$ for all $t\ge s$;
--   2. if two control strategies $u,u'$ agree at all stages $t\ge s$, then $v^u_t(M)=v^{u'}_t(M')$ for all $t\ge s$.
--
--   This is the "tail" structure behind the interpretation in Theorem 13.3.1: $v_t(i)$ is the min-max expected cost over control and nature policies on the horizon $t,\dots,N-1$, starting from state $i$ at time $t$. Changing costs, uncertainty sets or decisions before time $s$ does not affect the values from $s$ on.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 ('v_t(i) is the minimum, w.r.t. control policies over the horizon t, t+1, ..., N-1, of the maximal, over the nature policies over the same horizon, expected control cost'), recursions (13.3.1) and (13.3.4), pp. 349-351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_depends_on_tail {n m N : ℕ} (M M' : Robust.Model n m N) (s : ℕ)
    (hc : ∀ (t : Fin N) i a, s ≤ t.val → M.cost t i a = M'.cost t i a)
    (hr : ∀ (t : Fin N) i a, s ≤ t.val → M.rows t i a = M'.rows t i a)
    (hT : M.terminal = M'.terminal) :
    (∀ t : ℕ, s ≤ t → Robust.robustValue M t = Robust.robustValue M' t) ∧
    (∀ u u' : Robust.Control n m N, (∀ t : Fin N, s ≤ t.val → u t = u' t) →
      ∀ t : ℕ, s ≤ t → Robust.policyValue M u t = Robust.policyValue M' u' t) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
