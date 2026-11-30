-- Prove2me | Theorems.hex_2d.hex_cc.Thm_MetricTSPSublinear_mst_net_insert_le
-- name    : MetricTSPSublinear.mst_net_insert_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:40.829141+00:00
-- url     : https://prove2.me/theorems/2dcc40f1-bb0c-50ab-84d2-6710a0e3d604
-- title:
--   MST net extension: $M(V)\le M(N)+\sum_{v\notin N}d(v,\rho(v))$
-- statement:
--   A spanning tree of a net extends to a spanning tree of the whole space by hanging each remaining point on its representative. This is the MST counterpart of `tsp_net_insert_le`, with factor $1$ instead of $2$. It is the basic upper bound relating the MST of a point set to the MST of a net or of representatives, the comparisons behind the estimation of $M$ in Azarmehr–Behnezhad (Sections 5 and 8; cf. Claim 3.2).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $m\ge1$ and let $\iota:\{0,\dots,m-1\}\to V$ be injective, with image $N$ (the net). Let $\rho:V\to\{0,\dots,m-1\}$ be any assignment of representatives. Write $M(\cdot)$ for minimum spanning tree weight and $d_\iota(i,j)=d(\iota(i),\iota(j))$ for the induced metric on the net.
--
--   **Claim.**
--   $$M(V)\;\le\;M(d_\iota)+\sum_{v\in V\setminus N}d\bigl(v,\iota(\rho(v))\bigr).$$
--
--   With $\rho(v)$ a nearest net point, this reads $M(V)\le M(N)+\sum_{v\notin N}d(v,N)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, net/representative reductions (Sections 5, 8); cf. Claim 3.2

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_net_insert_le {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) (ρ : Fin n → Fin m) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) +
      ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  sorry

end MetricTSPSublinear
