-- Prove2me | Theorems.hex_41.hex_c6.Thm_MetricTSPSublinear_cycle_metric_cutLP
-- name    : MetricTSPSublinear.cycle_metric_cutLP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:49.867876+00:00
-- url     : https://prove2.me/theorems/41c6df66-519f-58b3-ba01-66bb6dc7cc80
-- title:
--   Section 2.1.2: the unit cycle metric has $K=n/2\approx M/2$
-- statement:
--   The second example of the technical overview of Azarmehr–Behnezhad (Section 2.1.2): "Let the metric be induced by a cycle with unit edges. In other words, taking a path of unit-weight edges as the MST, there is a shortcut of weight 1 between its endpoints. In this case, the optimal solution of (P) is obtained by setting $x_e=1/2$ on the cycle, yielding $K=\frac n2\approx\frac M2$."
--
--   Here (P) is the Cut LP
--   $$K=\min\Bigl\{\sum_e w_ex_e\ :\ x(\delta(A))\ge1\ (\emptyset\ne A\subsetneq V),\ x\ge0\Bigr\}.$$
--
--   **Setting.** Let $n\ge3$ and $V=\{0,1,\dots,n-1\}$ with the unit cycle metric
--   $$d(i,j)=\min\bigl(|i-j|,\ n-|i-j|\bigr).$$
--
--   **Claim.** The Cut LP value of this metric is
--   $$K=\frac n2 .$$
--
--   The MST is a Hamiltonian path of weight $M=n-1$, so $K=\frac n2\approx\frac M2$. Together with `path_metric_cutLP` ($K=M$), this shows both ends of $\frac M2\le K\le M$ are attained up to lower-order terms.
--
--   **Formalization Note** $K$ is the platform's `cutLP d Finset.univ`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.2, example 2 (p.4)

import Mathlib
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cycle_metric_cutLP (n : ℕ) (hn : 3 ≤ n) :
    cutLP (fun i j : Fin n => min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|))
      Finset.univ = (n : ℝ) / 2 := by sorry

end MetricTSPSublinear
