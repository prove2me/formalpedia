-- Prove2me | Theorems.hex_11.hex_df.Thm_MetricTSPSublinear_cutLP_le_half_subtour
-- name    : MetricTSPSublinear.cutLP_le_half_subtour
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:08.977479+00:00
-- url     : https://prove2.me/theorems/11df7f3f-5aac-5f66-8d18-d13a954d06d1
-- title:
--   Sec 2.1.1: Cut LP vs subtour LP rescaling, $2K\le\mathrm{HK}$
-- statement:
--   The easy direction of the remark in **Section 2.1.1 (The Cut LP)** of Azarmehr–Behnezhad: "In fact, under metric weights, the Cut LP is equivalent to the well-known subtour-elimination LP up to rescaling [10, 13], which has served as a key tool in TSP approximation."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, and $K$ is the value of the Cut LP (P).
--   2. A point $x=(x_{uv})$ of the subtour-elimination (Held–Karp) relaxation satisfies: $x$ is symmetric with zero diagonal, $0\le x_{uv}\le1$, $\sum_ux_{vu}=2$ for every $v$, and
--   $$\sum_{u\in A}\sum_{v\notin A}x_{uv}\ge2\qquad(\emptyset\ne A\subsetneq V).$$
--   Its cost is $\frac12\sum_u\sum_vd(u,v)\,x_{uv}$, and $\mathrm{HK}$ is the infimum of this cost over all such points.
--
--   **Claim.**
--
--   1. For every subtour-LP point $x$,
--   $$2K\le\tfrac12\sum_u\sum_vd(u,v)\,x_{uv}.$$
--   2. Consequently, if the subtour LP is feasible (e.g. $n\ge3$), then
--   $$2K\le\mathrm{HK} .$$
--
--   This is the rescaling $x\mapsto x/2$ from subtour points to Cut-LP points. The reverse inequality $\mathrm{HK}\le2K$ uses the parsimonious property for metric weights (Goemans–Bertsimas) and is not part of this statement.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 (The Cut LP), remark 'under metric weights, the Cut LP is equivalent to the well-known subtour-elimination LP up to rescaling [10, 13]' (p.3); easy direction

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem cutLP_le_half_subtour {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x →
      2 * cutLP d Finset.univ ≤ (1 / 2) * ∑ u, ∑ v, d u v * x u v) ∧
    ((∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x) →
      2 * cutLP d Finset.univ ≤ MetricTSP.hkValue d) := by sorry

end MetricTSPSublinear
