-- Prove2me | Theorems.hex_26.hex_02.Thm_MetricTSPSublinear_claim_8_7
-- name    : MetricTSPSublinear.claim_8_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:14.118249+00:00
-- url     : https://prove2.me/theorems/2602fc8d-c7b4-54c2-9d52-557ec149d9ef
-- title:
--   Claim 8.7: damaged regular cells lose at most $Q\,c_{\mathrm{dam}}\,w(B)$ in expectation
-- statement:
--   **Claim 8.7** of Azarmehr–Behnezhad: the damaged regular cells carry little surviving hanging weight in expectation,
--   $$
--   \mathbb E\Big[\sum_{P\text{ damaged}}(R_P-G_P)\Big]\;\le\;Q\cdot c_{\mathrm{dam}}\cdot w(B),\qquad c_{\mathrm{dam}}=\Big(\frac{36r}{\ell}+\delta\Big)\frac{\ell}{3r-\mu},
--   $$
--   where $w(B)=w(C)-w(C^*)$ is the weight removed by the alignment and $\mu<3r$ is the mesh of the subdivided core.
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
--   The paper states the bound as $12\,Q\,w(B)$; $c_{\mathrm{dam}}\to12$ as $\delta,\mu\to0$. It bounds the damaged-cell loss term of Lemma 8.1.
--
--   **Formalization Note** The structures `Inst`, `Core`, `Cmp`, `CellDec`, `Par`, `ParOK`, `PortDensity` and the quantities `RP`, `GPreg`, `GPcon`, `mPc` are those of the published definition module `MTSPR_MATH3` (namespace `MTSPS8`); the expectation is `MTSPS8.avg`, the average over the finite sample space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1, Claim 8.7 and its proof (p.27)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_7 {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ) (hok : MTSPS8.ParOK Co pr δ) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) ≤
      pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by sorry

end MetricTSPSublinear
