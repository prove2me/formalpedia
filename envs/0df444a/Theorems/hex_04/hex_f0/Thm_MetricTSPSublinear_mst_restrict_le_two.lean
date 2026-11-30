-- Prove2me | Theorems.hex_04.hex_f0.Thm_MetricTSPSublinear_mst_restrict_le_two
-- name    : MetricTSPSublinear.mst_restrict_le_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:00.011899+00:00
-- url     : https://prove2.me/theorems/04f0c642-c8e8-537e-87b6-9c12720a1837
-- title:
--   Steiner ratio: $M(S)\le2M(V)$ for $S\subseteq V$
-- statement:
--   Restricting a metric to a subset can increase the minimum spanning tree weight, because the deleted points may have served as Steiner points. The increase is at most a factor $2$. This classical Steiner-ratio bound follows from the tour sandwich of **Claim 3.3** of Azarmehr–Behnezhad ($M\le\mathrm{TSP}\le M+K$) together with $K\le M$ (**Claim 3.2**). It matters whenever MST weights of sampled or contracted point sets are compared with the MST weight of the whole input.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $m\ge1$ and let $\iota:\{0,\dots,m-1\}\to V$ be injective, describing an $m$-point subset $S\subseteq V$ with induced metric $d_\iota(i,j)=d(\iota(i),\iota(j))$. Write $M(\cdot)$ for the minimum spanning tree weight.
--
--   **Claim.**
--   $$M(S)\;\le\;2\,M(V).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2 and 3.3 (Section 3, p.11)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_restrict_le_two {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) ≤ 2 * DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
