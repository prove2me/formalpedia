-- Prove2me | Theorems.hex_21.hex_0c.Thm_MetricTSPSublinear_claim_8_6
-- name    : MetricTSPSublinear.claim_8_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:08.495047+00:00
-- url     : https://prove2.me/theorems/210c1576-3f18-5f1b-ac10-3bc5332d31e4
-- title:
--   Claim 8.6: $R_P-G_P\le m_P$ for regular cells
-- statement:
--   **Claim 8.6** of Azarmehr–Behnezhad: for every regular cell $P$ of a cell decomposition,
--   $$
--   R_P-G_P\;\le\;m_P,
--   $$
--   where $m_P$ is the minimum weight of a port-rooted spanning forest of $P$. In such a forest every point of $P$ is connected to exactly one port, and an edge costs the metric distance $d$ between points, or the core distance between a point's image and a port.
--
--   **Setting** (Section 8 of the paper, in the discrete model of the definition module `MTSPR_MATH3`). $T$ is the minimum spanning tree of the $n$-point metric $d$, rooted at a terminal; its edges are identified with their lower endpoints. $C$ is the computed core: a weighted tree on the nodes of the (subdivided) core, with a non-expansive map $q$ from points to core nodes. $T^*$ is the shortening of $T$ given by Lemma 5.5, with edge weights $w_{T^*}\ge0$, and $C^*\le C$ is the aligned core. An edge of $T$ is *hanging* if it is not in the hull of the core; every point $v$ has an attachment point $\mathrm{att}(v)$ on the hull, at hanging depth at most $r$. Each decomposition $\Delta$ partitions $C$ into cells $P$, separated by ports. A hanging edge is *crossing* if its endpoints lie in different cells.
--
--   **Quantities.** For a cell $P$:
--
--   1. $R_P$ is the $T^*$-weight of the hanging edges of $P$ that are not zeroed by the crossing modification (paths from crossing edges to their attachment points).
--   2. $G_P$ is the part of $R_P$ zeroed by the guard modification. For a regular cell this covers the paths of points within $6r$ of a port; for a contracted cell, the paths of points within $\lambda r$ of a port and their incident hanging edges.
--   3. $m_P$ is the weight of a minimum port-rooted spanning forest of the points of $P$.
--
--   A cell is *contracted* if it is a buffer cell, has at least $n^a$ points, or has $m_P>Q\ell$; otherwise it is *regular*. A regular cell is *damaged* if a guard segment at one of its ports (the edges within $6r$ of the port) keeps $C^*$-weight less than $3r$.
--
--   **Randomness.** The random decomposition $\Delta_\omega$, $\omega$ uniform in a finite set $\Omega$, satisfies the port-density interface (`PortDensity`). The expected number of ports on a fixed core path of length $L$ is at most $3L/\ell+\delta$, and the expected number within distance $\rho<\ell/2$ of a fixed node is at most $6\rho/\ell+\delta$. $\mathbb E$ denotes the average over $\omega$. The standing assumptions (`ParOK`) are $\ell,Q,n^a,\sigma>0$, $\lambda\ge1$, $\delta\ge0$, $12r<\ell$, $2\lambda r<\ell$, and mesh $\mu<3r$.
--
--   Since a regular cell has $m_P\le Q\ell$, the claim bounds the surviving hanging weight $R_P-G_P$ of each regular cell by $Q\ell$. This is the input to the Markov argument of Claim 8.7.
--
--   **Formalization Note** The structures `Inst`, `Core`, `Cmp`, `CellDec`, `Par`, `ParOK`, `PortDensity` and the quantities `RP`, `GPreg`, `GPcon`, `mPc` are those of the published definition module `MTSPR_MATH3` (namespace `MTSPS8`); the expectation is `MTSPS8.avg`, the average over the finite sample space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1, Claim 8.6 and its proof (p.27)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_6 {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) (Δ : MTSPS8.CellDec Co) (P : Δ.Idx) (hP : ¬ Δ.Contracted pr P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P := by sorry

end MetricTSPSublinear
