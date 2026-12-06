-- Prove2me | Theorems.hex_3b.hex_64.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:09:48.812096+00:00
-- url     : https://prove2.me/theorems/3b64dbf3-aa01-5ee5-b6d8-1dd127efbcfe
-- title:
--   Result 9.10, Bernstein build B2-X: cluster-point extraction for mass-bounded finite measures supported on [0,1]
-- statement:
--   Leaf B2-X of the Hausdorff route to Bernstein's representation theorem (node B2, the Hausdorff moment problem on $[0,1]$). Any sequence of finite measures on $\mathbb{R}$ that are all supported on $[0,1]$ and have total mass uniformly bounded by $C$ admits a cluster point $\gamma$ in the weak (FiniteMeasure) topology, and $\gamma$ is again supported on $[0,1]$. This is the Prokhorov compactness of the set $\{\nu : \nu.mass \le C,\ \nu([0,1]^c) = 0\}$ of finite measures (Mathlib's `isCompact_setOfPred_finiteMeasure_le_of_isCompact` on the compact carrier $[0,1]$; no Helly selection theorem is needed), plus `IsCompact.exists_mapClusterPt`. Statement note: DECOMPOSITION.md prints the conclusion as `ClusterPt γ atTop μ`; the elaborable form filed here is `MapClusterPt γ atTop μ`, which is *defined* as `ClusterPt γ (Filter.map μ atTop)` — the same proposition.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Track A Bernstein extension build, leaf B2-X of the Hausdorff moment problem B2 (45d63946) per leaves/DECOMPOSITION.md, WORMHOLE/MDL v1.1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster :
  ∀ (μ : ℕ → FiniteMeasure ℝ) (C : ℝ≥0),
    (∀ n : ℕ, (μ n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) →
    (∀ n : ℕ, (μ n : Measure ℝ) Set.univ ≤ C) →
    ∃ γ : FiniteMeasure ℝ, (γ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      MapClusterPt γ atTop μ := by
  sorry

end Kyprianou.Ch09
