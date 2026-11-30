-- Prove2me | Theorems.hex_2a.hex_3f.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_rows_convexHull
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_rows_convexHull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:27:31.096329+00:00
-- url     : https://prove2.me/theorems/2a3fa879-02f9-58bf-af95-2333bc5ec127
-- title:
--   Interval weather uncertainty = segment between two extreme rows
-- statement:
--   The interval uncertainty set of the two-state weather chain in the flight-routing example is a polytope with two vertices.
--
--   Let $p^n$ be a nominal transition probability and $\delta\ge0$. The weather uncertainty model of Section 13.3 lets the probability $p$ of moving to the good state range over $|p-p^n|\le\delta$, with complementary probability $1-p$. Then
--
--   $$
--   \{(p,1-p):\ |p-p^n|\le\delta\}=\operatorname{conv}\big\{(p^n-\delta,\,1-p^n+\delta),\ (p^n+\delta,\,1-p^n-\delta)\big\},
--   $$
--
--   the segment between the two extreme transition rows.
--
--   Consequently the uncertainty sets of the example are polytopes, and the robust Bellman recursion (13.3.1) can be computed by maximizing over the two vertices only. This illustrates the tractability remark following Theorem 13.3.1 for polyhedral uncertainty sets.
--
--   **Formalization Note.** Rows are functions `Fin 2 → ℝ`, written with the vector notation `![x, y]`. No simplex condition is needed for the set identity.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3, Example 13.1.1 continued, p. 352 (uncertainty box U for the weather transition probabilities); Section 13.3.1 'Tractability Issues', p. 351 (convex hulls of the sets P^a_ti). https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_rows_convexHull (pn δ : ℝ) (hδ0 : 0 ≤ δ) :
    {p : Fin 2 → ℝ | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0} =
      convexHull ℝ {![pn - δ, 1 - (pn - δ)], ![pn + δ, 1 - (pn + δ)]} := by sorry

end RobustOpt2009.RobustMDP.RobustDP
