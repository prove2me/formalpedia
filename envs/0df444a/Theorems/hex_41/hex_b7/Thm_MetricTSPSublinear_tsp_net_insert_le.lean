-- Prove2me | Theorems.hex_41.hex_b7.Thm_MetricTSPSublinear_tsp_net_insert_le
-- name    : MetricTSPSublinear.tsp_net_insert_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:19.804256+00:00
-- url     : https://prove2.me/theorems/41b76b80-3d71-54ff-a72f-325c0dac78c4
-- title:
--   Net extension: $\mathrm{TSP}(V)\le\mathrm{TSP}(N)+2\sum_{v\notin N}d(v,\rho(v))$
-- statement:
--   A tour of a net extends to a tour of the whole space at the cost of a star from each remaining point to its net representative, traversed twice. This is the standard upper bound used when the TSP of a point set is compared with the TSP of a net or of a set of representatives. In Azarmehr–Behnezhad it underlies the reductions to nets and representatives (Sections 5 and 8) and complements the lower bounds of **Claim 3.3**. It generalizes `tsp_insert_le` from one point to arbitrarily many.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $m\ge1$ and $\iota:\{0,\dots,m-1\}\to V$, whose image $N=\iota(\{0,\dots,m-1\})$ is the net. Let $\rho:V\to\{0,\dots,m-1\}$ be any assignment of representatives. Write $d_\iota(i,j)=d(\iota(i),\iota(j))$ for the induced instance on the net.
--
--   **Claim.**
--   $$\mathrm{TSP}(d)\;\le\;\mathrm{TSP}(d_\iota)+2\sum_{v\in V\setminus N}d\bigl(v,\iota(\rho(v))\bigr).$$
--
--   Taking $\rho(v)$ to be a nearest net point gives $\mathrm{TSP}(V)\le\mathrm{TSP}(N)+2\sum_{v\notin N}d(v,N)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, reductions to nets/representatives (Sections 5, 8); cf. Claim 3.3

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_net_insert_le {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (ρ : Fin n → Fin m) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) +
      2 * ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  sorry

end MetricTSPSublinear
