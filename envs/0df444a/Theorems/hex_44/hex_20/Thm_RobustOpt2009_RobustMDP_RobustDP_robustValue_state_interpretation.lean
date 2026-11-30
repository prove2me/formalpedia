-- Prove2me | Theorems.hex_44.hex_20.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_state_interpretation
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_state_interpretation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:27:53.60363+00:00
-- url     : https://prove2.me/theorems/442091b5-f953-5a2a-a31e-84fdd6c32272
-- title:
--   $v_t(i)$ = min over controls of worst-case cost from state $i$ at time $t$ (Thm 13.3.1)
-- statement:
--   This is the game-theoretic meaning of the robust Bellman values stated in Theorem 13.3.1.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Let $v_t$ be the robust Bellman recursion (13.3.1). For a control policy $u$, a stage $t$ and a state $i$, let
--
--   $$
--   \overline C_t(u;e_i)=\sup_{P}\ C_t(u,P;e_i)
--   $$
--
--   be the worst case, over all admissible nature policies $P$, of the expected control cost accumulated from stage $t$ through $N$, when at time $t$ the system is at state $i$. Here $e_i$ is the point mass at $i$.
--
--   **Theorem.** For every stage $t$ and every state $i$,
--
--   $$
--   v_t(i)=\min_{u}\ \overline C_t(u;e_i),
--   $$
--
--   and the minimum over control policies is attained.
--
--   In the words of Theorem 13.3.1: $v_t(i)$ is the minimum, with respect to control policies over the horizon $t,t+1,\dots,N-1$, of the maximal, over nature policies over the same horizon, expected control cost, provided that at time $t$ the controlled system is at state $i$.
--
--   **Formalization Note.** The worst-case cost is `Robust.worstCost M u t q` with $q$ = `Robust.pointMass i`. Control policies are functions on all stages, and only stages $\ge t$ affect the cost from stage $t$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, p. 350 ('Here v_t(i) is the minimum, w.r.t. control policies over the horizon t, t+1, ..., N-1, of the maximal, over the nature policies over the same horizon, expected control cost, provided that at time t the controlled system is at state i'). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_state_interpretation {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (i : Fin n) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u t (Robust.pointMass i))
      (Robust.robustValue M t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
