-- Prove2me | Theorems.hex_18.hex_30.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_worst_row
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_worst_row
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:39.292775+00:00
-- url     : https://prove2.me/theorems/18308be8-d682-5bc3-8934-026422a9ce59
-- title:
--   Interval uncertainty: worst-case row (13.3.3) is the endpoint $p^n\pm\delta$ toward the costlier state
-- statement:
--   For interval uncertainty, nature's worst-case choice of transition row (13.3.3) is explicit: move the probability to the endpoint of the interval that favors the more expensive state.
--
--   Let $p^n$ be a nominal transition probability and $\delta$ a radius with $0\le\delta\le\min\{p^n,1-p^n\}$. Let
--
--   $$
--   \mathcal S=\{(p,1-p):|p-p^n|\le\delta\}
--   $$
--
--   be the uncertainty set of the two-state weather chain in the flight example. Let $v=(v_0,v_1)$ be a continuation value, and set
--
--   $$
--   p^*=\begin{cases}(p^n+\delta,\ 1-p^n-\delta), & v_0\ge v_1,\\ (p^n-\delta,\ 1-p^n+\delta), & v_0<v_1.\end{cases}
--   $$
--
--   Then $p^*\in\mathcal S$, and $p^*$ maximizes the expected continuation value over $\mathcal S$:
--
--   $$
--   (p^*)^\top v=\max_{p\in\mathcal S}p^\top v .
--   $$
--
--   Thus the worst-case nature policy of Theorem 13.3.1, rule (13.3.3), is the bang-bang rule "shift probability mass toward the costlier state as far as the uncertainty allows". In the flight example, nature makes bad weather as likely as permitted whenever bad weather is more expensive for the remaining flight.
--
--   **Formalization Note.** States are indices $0,1$ of `Fin 2`, and rows are written `![x, y]`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case nature policy (13.3.3), p. 350; Example 13.1.1 continued, p. 352 (weather uncertainty box). https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_worst_row (pn δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ pn) (hδ2 : δ ≤ 1 - pn)
    (v : Fin 2 → ℝ) :
    let S : Set (Fin 2 → ℝ) := {p | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0}
    let pstar : Fin 2 → ℝ :=
      if v 1 ≤ v 0 then ![pn + δ, 1 - (pn + δ)] else ![pn - δ, 1 - (pn - δ)]
    pstar ∈ S ∧
    IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' S) (∑ j, pstar j * v j) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
