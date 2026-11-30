-- Prove2me | Theorems.hex_06.hex_9a.Thm_BatchMaxService_Metric_primTree_work_le
-- name    : BatchMaxService.Metric.primTree_work_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:21.374463+00:00
-- url     : https://prove2.me/theorems/069a0496-310f-4ed4-88f6-2e169b6a1adb
-- title:
--   Charged work of the concrete Prim implementation
-- statement:
--   For every terminal set $A\subseteq X$ with $|X|=N$, the work counter of the concrete Prim implementation (each cut scan charged for all $N^2$ site pairs) satisfies
--   $$\mathrm{work}(\mathrm{Prim}(A))\le 100\,(N+1)^5 .$$
--
--   This gives the polynomial tree-procedure hypothesis of Proposition 5.6 for Algorithm 4.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Theorem 5.8 proof, running time (printed p. 18)

import Mathlib
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- Charged work of the concrete Prim implementation. -/
theorem primTree_work_le {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n)) :
    (primTree A).2 ≤ 100 * (n + 1) ^ 5 := by sorry

end BatchMaxService.Metric
