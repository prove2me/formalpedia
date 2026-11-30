-- Prove2me | Theorems.hex_1e.hex_53.Thm_MetricTSPSublinear_tsp_insert_le
-- name    : MetricTSPSublinear.tsp_insert_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:36.399129+00:00
-- url     : https://prove2.me/theorems/1e531783-47b8-5395-b0de-b00fba6b82a5
-- title:
--   Point insertion: $\mathrm{TSP}(V)\le\mathrm{TSP}(V\setminus v)+2d(v,u)$
-- statement:
--   Inserting one point into a metric TSP instance increases the optimal tour length by at most twice the distance from the new point to any existing point. Together with `tsp_restrict_le` (deleting points never increases $\mathrm{TSP}$), this is the TSP counterpart of the Cut LP estimates `cutLP_far_point` and `cutLP_union_le`. Such estimates are what make $\mathrm{TSP}$, $M$ and $K$ stable under the point-set modifications used by Azarmehr–Behnezhad (contracting a net, adding or removing representatives; Sections 5 and 8).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $m\ge1$ and $\iota:\{0,\dots,m-1\}\to V$ be a map whose image together with one extra point $v$ covers $V$. Let $d_\iota(i,j)=d(\iota(i),\iota(j))$ be the induced instance.
--
--   **Claim.** For every $j_0\in\{0,\dots,m-1\}$,
--   $$\mathrm{TSP}(d)\;\le\;\mathrm{TSP}(d_\iota)+2\,d\bigl(v,\iota(j_0)\bigr).$$
--
--   Taking $j_0$ to be the point nearest to $v$ gives $\mathrm{TSP}(V)\le\mathrm{TSP}(V\setminus\{v\})+2\,d(v,V\setminus\{v\})$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3) and the point-set modifications of Sections 5, 8

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_insert_le {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (v : Fin n) (hcov : ∀ u, u = v ∨ ∃ j, ι j = u) (j0 : Fin m) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) + 2 * d v (ι j0) := by
  sorry

end MetricTSPSublinear
