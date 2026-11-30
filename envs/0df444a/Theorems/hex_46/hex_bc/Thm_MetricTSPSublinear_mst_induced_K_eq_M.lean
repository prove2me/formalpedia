-- Prove2me | Theorems.hex_46.hex_bc.Thm_MetricTSPSublinear_mst_induced_K_eq_M
-- name    : MetricTSPSublinear.mst_induced_K_eq_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:01.681515+00:00
-- url     : https://prove2.me/theorems/46bcd0d8-4c0d-595c-ac49-b7cc0f287987
-- title:
--   Footnote 2: $K=M$ whenever the metric is induced by the MST
-- statement:
--   Footnote 2 of the overview of Azarmehr–Behnezhad (Section 2.1.2). After the path example, which has $K=n-1=M$, the footnote says: "This is more generally true whenever the metric is induced by the MST."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$. $M$ is the weight of a minimum spanning tree, and $K$ is the value of the Cut LP (P) on $V$.
--   2. $T$ (edge set $E$) is a minimum spanning tree of the complete graph with edge weights $w_T(\{u,v\})=d(u,v)$.
--   3. The metric is **induced by $T$**: for all $u,v$, $d(u,v)=d_T(u,v)$, the total weight of the edges on the $u$–$v$ path of $T$.
--
--   **Claim.**
--   $$K=M=w(T).$$
--
--   This is the extremal case of the inequality $K\le M$ (Claim 3.2). It is the regime the algorithm must recognise, where $\mathrm{TSP}\approx 2M$.
--
--   **Formalization Note** Path weights use `treeDist E (edgeCost d)`, the sum over the edges of $E$ separating $u$ from $v$. `IsMSTOf d univ E` says that $E$ is a spanning tree of minimum `treeWeight`. The second conjunct records $M=w(T)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.2, footnote 2 (p.4)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_d9.hex_01.Def_DoublingMST_IsMSTOf

namespace MetricTSPSublinear

theorem mst_induced_K_eq_M {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (hind : ∀ u v, treeDist E (DoublingMST.edgeCost d) u v = d u v) :
    cutLP d Finset.univ = DoublingMST.mstWeight d ∧ DoublingMST.mstWeight d = DoublingMST.treeWeight d E := by
  sorry

end MetricTSPSublinear
