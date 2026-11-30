-- Prove2me | Theorems.hex_3e.hex_2f.Thm_BatchMaxService_Metric_openTraversal_work_le
-- name    : BatchMaxService.Metric.openTraversal_work_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:17.243159+00:00
-- url     : https://prove2.me/theorems/3e2fb031-89fa-495c-9ce4-abed5439175b
-- title:
--   Charged work of the open traversal
-- statement:
--   For every raw tree record $F$ on $X$ with $|X|=N$ and all sites $s,e$, the work counter of the open depth-first traversal (rooting scan plus tour construction) satisfies
--   $$\mathrm{work}(\mathrm{openTraversal}(F,s,e))\le 1000\,(N+1)^6 .$$
--
--   No tree property of $F$ is assumed: the bound holds for any finite edge set.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Theorem 5.8 proof, running time (printed p. 18); proof of Proposition 5.6 (printed p. 18)

import Mathlib
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- Charged work of the rooting scan plus the open depth-first tour, for an arbitrary
    raw tree record. -/
theorem openTraversal_work_le {n : ℕ} (F : MetricTree n) (s e : Fin n) :
    (openTraversal F s e).2 ≤ 1000 * (n + 1) ^ 6 := by sorry

end BatchMaxService.Metric
