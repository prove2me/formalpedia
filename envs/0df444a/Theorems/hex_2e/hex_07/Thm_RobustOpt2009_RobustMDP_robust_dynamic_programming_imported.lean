-- Prove2me | Theorems.hex_2e.hex_07.Thm_RobustOpt2009_RobustMDP_robust_dynamic_programming_imported
-- name    : RobustOpt2009.RobustMDP.robust_dynamic_programming_imported
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:11.293576+00:00
-- url     : https://prove2.me/theorems/2e079da1-4824-42d4-8a52-78f5fd36a3cf
-- title:
--   Robust Dynamic Programming, Theorem 13.3.1 (definitions imported)
-- statement:
--   This is the statement of [the mission goal](https://prove2.me/theorems/3c9db09f-079a-4756-bc2f-e01d54bb76ea) with identical types. It imports the definitions from the module `RobustOpt2009_RobustMDP_Robust` instead of declaring them inline, because the verifier cannot check statements whose formal statement declares definitions.
--
--   Consider a finite-horizon Markov decision problem with finite nonempty state and action sets, stage costs $c_t(i,a)$, terminal costs $c_N(i)$ and an initial distribution $q_0$. Every transition row $p^a_{ti}$ ranges over a nonempty closed set $P^a_{ti}$ of probability vectors, independently across $(t,i,a)$. Let $v$ be the robust recursion
--   $$v_N=c_N,\qquad v_t(i)=\min_{a}\Big[c_t(i,a)+\max_{p\in P^a_{ti}}\sum_j p(j)v_{t+1}(j)\Big].$$
--   Then:
--
--   1. $v_t(i)$ is the minimum over controls of the worst-case expected cost from state $i$ at time $t$, and $\min_u\max_p C_N(u,p)=q_0^Tv_0$.
--   2. A greedy control (13.3.2) and a worst-case nature policy (13.3.3) exist.
--   3. Every greedy control is optimal, with worst-case cost $v_t(i)$ from each state and time, and worst-case total cost $q_0^Tv_0$ attained.
--   4. A greedy control paired with worst rows has expected cost exactly $q_0^Tv_0$.
--   5. For any control $u$, the recursion (13.3.4) gives its attained worst-case costs $v^u_t(i)$ and $q_0^Tv^u_0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Theorem 13.3.1 with (13.3.1)-(13.3.4), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP

theorem robust_dynamic_programming_imported {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (M : Robust.Model n m N) (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
      IsLeast (Set.range fun u : Robust.Control n m N =>
        Robust.worstCost M u t (Robust.pointMass i)) (Robust.robustValue M t i)) ∧
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q)
      (∑ i, q i * Robust.robustValue M 0 i) ∧
    (∃ u : Robust.Control n m N, Robust.Greedy M u) ∧
    (∃ P : Robust.Nature M, Robust.WorstRows M P) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        Robust.worstCost M u t (Robust.pointMass i) = Robust.robustValue M t i) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.robustValue M 0 i)) ∧
    (∀ (u : Robust.Control n m N) (P : Robust.Nature M),
      Robust.Greedy M u → Robust.WorstRows M P →
      Robust.costFrom M.toData u P.val 0 q = ∑ i, q i * Robust.robustValue M 0 i) ∧
    (∀ u : Robust.Control n m N,
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        IsGreatest (Set.range fun P : Robust.Nature M =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i)) (Robust.policyValue M u t i)) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.policyValue M u 0 i)) := by sorry

end RobustOpt2009.RobustMDP
