-- Prove2me | Theorems.hex_36.hex_16.Thm_DbarRegularity_exists_pos_forall_norm_le_ne_zero_of_continuousOn
-- name    : DbarRegularity.exists_pos_forall_norm_le_ne_zero_of_continuousOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:11:07.440932+00:00
-- url     : https://prove2.me/theorems/3616f6a1-9db3-52a5-8321-1d74da54f525
-- title:
--   A uniform radius of non-vanishing around a compact set
-- statement:
--   Let $X$ be a topological space, $Z\subseteq X$ compact, $E,F$ normed groups, $r>0$, and let $\Phi:X\times E\to F$ be continuous on $Z\times B(0,r)$ with $\Phi(z,0)\neq0$ for every $z\in Z$. Then there is $\delta$ with $0<\delta<r$ such that
--   $$\Phi(z,v)\neq0\qquad\text{for all }z\in Z\text{ and }\|v\|\le\delta .$$
--
--   Role: produces a uniform tube around $Z\times\{0\}$ on which a chart map avoids the origin; used for the chart of the Cauchy-Riemann operator in the Lemma 3.5 tree (where $Z$ is the closed unit disk).
--
--   **Formalization Note**: $B(0,r)$ is `ball (0 : E) r` and continuity is `ContinuousOn Φ (Z ×ˢ ball 0 r)`; no continuity outside $Z\times B(0,r)$ is assumed.
-- source:
--   Standard

import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Basic

namespace DbarRegularity

open Metric

/-- A uniform radius of non-vanishing. Let `Z` be a compact subset of a topological space `X`, `r > 0`,
and let `Φ : X × E → F` be continuous on `Z × B(0, r)` with `Φ (z, 0) ≠ 0` for `z ∈ Z`. Then there is
`0 < δ < r` such that `Φ (z, v) ≠ 0` for all `z ∈ Z` and `‖v‖ ≤ δ`. -/
theorem exists_pos_forall_norm_le_ne_zero_of_continuousOn {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (Z : Set X) (hZ : IsCompact Z) (r : ℝ)
    (hr : 0 < r) (Φ : X × E → F) (hΦ : ContinuousOn Φ (Z ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ Z, Φ (z, 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ z ∈ Z, ∀ v : E, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 := by
  sorry

end DbarRegularity
