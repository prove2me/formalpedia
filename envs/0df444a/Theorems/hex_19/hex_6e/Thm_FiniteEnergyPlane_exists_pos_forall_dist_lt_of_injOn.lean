-- Prove2me | Theorems.hex_19.hex_6e.Thm_FiniteEnergyPlane_exists_pos_forall_dist_lt_of_injOn
-- name    : FiniteEnergyPlane.exists_pos_forall_dist_lt_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T20:38:41.849488+00:00
-- url     : https://prove2.me/theorems/196ecfd5-1a34-56e0-a173-3a827fb17e69
-- title:
--   Quantitative continuity of the inverse of a continuous injection on a compact set
-- statement:
--   Let $X,Y$ be metric spaces, $K\subseteq X$ compact, and $f:X\to Y$ continuous and injective on $K$. Then for every $x\in K$ and $\varepsilon>0$ there is $\eta>0$ such that
--   $$w\in K,\ d(f(w),f(x))<\eta\ \Longrightarrow\ d(w,x)<\varepsilon .$$
--
--   Role: continuity of the inverse of a continuous injection on a compact set, at a point, in quantitative form.
--
--   **Formalization Note** Continuity and injectivity on $K$ are `ContinuousOn f K` and `Set.InjOn f K`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact

namespace FiniteEnergyPlane

/-- A continuous injective map on a compact set is uniformly invertible near each of its points: for
`x ∈ K` and `ε > 0` there is `η > 0` such that every `w ∈ K` with `dist (f w) (f x) < η` satisfies
`dist w x < ε`. -/
theorem exists_pos_forall_dist_lt_of_injOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K) (x : X)
    (hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ K, dist (f w) (f x) < η → dist w x < ε := by
  sorry

end FiniteEnergyPlane
