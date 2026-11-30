-- Prove2me | Theorems.hex_13.hex_78.Thm_MetricTSPSublinear_peeling_conflict_sum
-- name    : MetricTSPSublinear.peeling_conflict_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:25:07.50725+00:00
-- url     : https://prove2.me/theorems/13785104-1471-5de1-808a-5e6e78d2a68b
-- title:
--   Peeling phase: $\sum_{e\notin X}D(e)\le\Delta|U|$ and $|X'|\le\varepsilon U^*$
-- statement:
--   The double-counting and discard bound from the **peeling phase** of Section 9.2.2 (Estimating $\tau$) of Azarmehr–Behnezhad: "Consider any edge segment $e$ not removed by $X$, and let $D(e)$ denote the number of its potential conflicts not in $\mathcal X$. Due to the peeling, it holds that $\sum_{e\notin X}D(e)\le\Delta|U|$. Let $U^*=2\widehat M/\sigma$ be an upper bound for the total number of segments. We discard any segment $e$ with $D(e)>\frac{\Delta|U|}{\varepsilon U^*}$ … the size of the maximum matching decreases by at most $|X'|\le\varepsilon U^*$."
--
--   **Setting.**
--
--   1. $U$ is a finite set of (potential) representations, and $\mathcal X\subseteq U$ is the set of removed representations.
--   2. $S$ is a finite set of surviving edge segments, and each $e\in S$ has a set $\mathrm{PC}(e)\subseteq U$ of potential conflicts. Write $D(e)=|\mathrm{PC}(e)\setminus\mathcal X|$.
--   3. Peeling guarantee: every representation $\rho\notin\mathcal X$ is a potential conflict of at most $\Delta$ surviving segments, i.e. $|\{e\in S:\rho\in\mathrm{PC}(e)\}|\le\Delta$.
--   4. $U^*>0$ and $\varepsilon>0$.
--
--   **Claim.**
--   $$\sum_{e\in S}D(e)\le\Delta\,|U|,\qquad\Bigl|\Bigl\{e\in S: D(e)>\frac{\Delta|U|}{\varepsilon U^*}\Bigr\}\Bigr|\le\varepsilon U^*.$$
--
--   The first bound makes "due to the peeling" precise. The second bounds the number $|X'|$ of discarded segments, which is the loss in the maximum matching (see `discard_step`).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2 (Estimating tau), Peeling Phase, bound sum D(e) <= Delta|U| and discard threshold Delta|U|/(eps U*) (p.39)

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace MetricTSPSublinear

theorem peeling_conflict_sum {Seg Rep : Type} [Fintype Seg] [Fintype Rep] [DecidableEq Seg]
    [DecidableEq Rep] (PC : Seg → Finset Rep) (X : Finset Rep) (S : Finset Seg) (Δ : ℕ)
    (hdeg : ∀ r, r ∉ X → (S.filter (fun e => r ∈ PC e)).card ≤ Δ)
    (Ustar ε : ℝ) (hU : 0 < Ustar) (hε : 0 < ε) :
    ∑ e ∈ S, (PC e \ X).card ≤ Δ * Fintype.card Rep ∧
    ((S.filter (fun e => (Δ * Fintype.card Rep : ℝ) / (ε * Ustar) < ((PC e \ X).card : ℝ))).card : ℝ)
      ≤ ε * Ustar := by sorry

end MetricTSPSublinear
