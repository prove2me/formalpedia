-- Prove2me | Theorems.hex_3d.hex_1a.Thm_MetricTSPSublinear_lemma_8_1
-- name    : MetricTSPSublinear.lemma_8_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:24.903103+00:00
-- url     : https://prove2.me/theorems/3d1a24e8-8cf8-527c-b550-1b2e53204088
-- title:
--   Lemma 8.1: the expected weight of the dual solution
-- statement:
--   **Lemma 8.1** of Azarmehr–Behnezhad (first bound, for $L-\tau$): the objective of the dual solution built from the random cell decomposition satisfies
--   $$
--   \mathbb E[L-\tau]\;\ge\;w(T^*)-8\big(M-w(T^*)\big)-Q\,c_{\mathrm{dam}}\,w(B)-\frac{2M}{Q}-\frac{M}{\lambda}-9n\sigma-\mathrm{err},
--   $$
--   where
--   $$L-\tau=\sum_{P\text{ regular}}K_P+\sum_{P\text{ contracted}}\big(A_P-2\tau_P\big)$$
--   and the error term $\mathrm{err}$ (the paper's $o(M)$) is
--   $$\mathrm{err}=r\Big(\frac{3M}{\ell}+n\delta\Big)+nr\Big(\frac{36r}{\ell}+\delta\Big)+3nr\Big(\frac{6\lambda r}{\ell}+\delta\Big)+12r\Big(\frac{K(S)}{\ell}+\kappa\Big)+\beta_{\mathrm{buf}}+\frac{n\ell}{n^a}.$$
--   Here $c_{\mathrm{dam}}=(36r/\ell+\delta)\ell/(3r-\mu)$ replaces the paper's $12$. $\beta_{\mathrm{buf}}$ bounds the total length of the buffer cells, and $n^a$ is the population threshold. The hypotheses are that $K_P$ bounds every feasible local solution of each regular cell, and that $t$ consists of optimal admissible shortenings of the cell fragments.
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
--   **Contracted cells.** $F_{\mathrm{root}}$ is the rooted minimum spanning forest of Section 5 (structure `Frags`). Its restriction to the unguarded points of contracted cells, outside $F_{\mathrm{split}}$, splits into *cell fragments* $F$, each with a root $o_F$. A shortening $t$ of a fragment is *admissible* (constraints (10)) if:
--
--   1. it is supported on the fragment edges, with $0\le t\le w_T$;
--   2. it is dominated by $d$ inside $F$;
--   3. it satisfies $d_t(v,o_F)\le d(v,x)$ for $v\in F$ and $x\notin F$;
--   4. every vertex has depth $d_t(v,o_F)\le\lambda r$.
--
--   $A_P$ is the total weight of the optimal admissible shortenings of the fragments of $P$, discretized to multiples of $\sigma$. $\tau_P$ is $\sigma$ times the minimum fractional vertex cover of the segment conflict graph (11) of these fragments.
--
--   This is the main analytic lemma of the paper. Combined with $w(T^*)\ge K-11D-O(\theta)$ and $w(B)\le 6D+\theta$ from Section 5, it gives $\mathbb E[L-\tau]\ge K-c_1D-o(M)$, the guarantee behind Lemma 9.1.
--
--   **Formalization Note** The structures `Inst`, `Core`, `Cmp`, `CellDec`, `Frags`, `Par`, `ParOK`, `PortDensity` and the quantities `RP`, `wP`, `wBP`, `AP`, `tauP`, `Lobj`, `cDam`, `errBudget` are those of the published definition module `MTSPR_MATH3` (namespace `MTSPS8`); admissibility (10) is `MTSP811.AdmissibleR`. The expectation is `MTSPS8.avg`, the average over the finite sample space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8, Lemma 8.1 (p.24) and its proof (Sections 8.1-8.3, pp.24-34)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_8_1 {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (Fr : MTSPS8.Frags I Co) (pr : MTSPS8.Par) {δ βbuf κ : ℝ} (hok : MTSPS8.ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    Cm.wTot - 8 * (I.M - Cm.wTot) - pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        MTSPS8.errBudget n I.M (MetricTSPSublinear.cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      MTSPS8.avg (fun ω => (dec ω).Lobj Fr pr (KP ω) (t ω)) := by
  sorry

end MetricTSPSublinear
