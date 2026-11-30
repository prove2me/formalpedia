-- Prove2me | Theorems.hex_19.hex_03.Thm_MetricTSPSublinear_cutLP_hk_tsp_chain
-- name    : MetricTSPSublinear.cutLP_hk_tsp_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:02.415606+00:00
-- url     : https://prove2.me/theorems/190313d0-ee0f-5e59-9107-38ff6b553de0
-- title:
--   Sec 2.1.1: $2K\le\mathrm{HK}\le\mathrm{TSP}$
-- statement:
--   The chain of relaxations behind **Section 2.1.1 (The Cut LP)** of Azarmehr–Behnezhad: "under metric weights, the Cut LP is equivalent to the well-known subtour-elimination LP up to rescaling [10, 13], which has served as a key tool in TSP approximation", together with the bound $2K\le\mathrm{TSP}$ of inequality (2).
--
--   **Setting.** $n\ge3$, and $d$ is a metric on $V=\{0,\dots,n-1\}$. $K$ is the Cut LP value (P), $\mathrm{HK}$ the Held–Karp (subtour-elimination) bound, and $\mathrm{TSP}$ the optimal tour cost.
--
--   **Claim.**
--   $$2K\le\mathrm{HK}\le\mathrm{TSP} .$$
--
--   The first inequality is the rescaling $x\mapsto x/2$ from subtour points to Cut-LP points. The second holds because the subtour LP relaxes TSP. Together they refine the bound $2K\le\mathrm{TSP}$ of (2) through the subtour LP.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 (The Cut LP), subtour-LP remark and inequality (2) (p.3)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem cutLP_hk_tsp_chain {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    2 * cutLP d Finset.univ ≤ MetricTSP.hkValue d ∧ MetricTSP.hkValue d ≤ MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
