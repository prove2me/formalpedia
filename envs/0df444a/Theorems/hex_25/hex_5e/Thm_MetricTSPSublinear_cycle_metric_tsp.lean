-- Prove2me | Theorems.hex_25.hex_5e.Thm_MetricTSPSublinear_cycle_metric_tsp
-- name    : MetricTSPSublinear.cycle_metric_tsp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:49.943318+00:00
-- url     : https://prove2.me/theorems/255ed7b1-729e-5916-8e8c-69a932d1b42b
-- title:
--   Cycle metric: $\mathrm{TSP}=n=2K$
-- statement:
--   On the cycle metric the Held–Karp lower bound of **Claim 3.3** of Azarmehr–Behnezhad ("$\max(M,2K)\le\mathrm{TSP}\le M+K$") is attained: $\mathrm{TSP}=2K$.
--
--   **Setting.** For $n\ge3$, place $V=\{0,1,\dots,n-1\}$ on a cycle of length $n$ and let
--   $$c(i,j)=\min\bigl(|i-j|,\;n-|i-j|\bigr)$$
--   be the shortest-arc distance. Let $\mathrm{TSP}$ be the optimal tour length and $K$ the Cut LP (subtour-elimination) value on $V$.
--
--   **Claim.**
--   $$\mathrm{TSP}=n=2K .$$
--
--   So the Held–Karp relaxation has no integrality gap on the cycle metric: the tour along the cycle (each edge with $x_e=1$) is optimal for both. It contrasts with the path metric, where $\mathrm{TSP}=2M=2K$ and the upper bound $M+K$ of Claim 3.3 is attained instead.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cycle_metric_tsp (n : ℕ) (hn : 3 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) ∧
    MetricTSP.tspOpt (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) =
      2 * cutLP (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) Finset.univ := by
  sorry

end MetricTSPSublinear
