-- Prove2me | Theorems.hex_17.hex_4c.Thm_BatchMaxService_Metric_normalized_certificate_le
-- name    : BatchMaxService.Metric.normalized_certificate_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:25.378914+00:00
-- url     : https://prove2.me/theorems/174c7afe-7170-5328-9a2b-d3533cb16c14
-- title:
--   Certificate bound on normalized schedules
-- statement:
--   Let $G_1,\dots,G_m$ be ordered request groups with windows $I_1=[T_0,T_1]$, $I_k=(T_{k-1},T_k]$ ($T_0=0$), values $0\le C_k\le T_k-T_{k-1}$ and $C_k\le\mathrm{ST}_X(\{x(q):q\in G_k\})$, with disjoint groups covering all requests of the input (the first group may contain the free initial dummy). Then every feasible **normalized** schedule $\tau$ (each nonempty batch is a block of complete consecutive arrival epochs served at its latest arrival time) satisfies
--   $$\sum_{k=1}^m C_k\le \mathrm{Delay}(\tau)+2\,\mathrm{Mov}(\tau).$$
--
--   This is the charging argument of Theorem 3.3: interior groups of a batch are paid by its delay, and every other group by the walk between its first and last service, each movement segment being counted at most twice.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Theorem 3.3 and its proof, (3.6)-(3.10) (printed pp. 7-8)

import Mathlib
import Definitions.hex_9f.hex_45.Def_BatchMaxService_Metric_Certificates

namespace BatchMaxService.Metric

/-- Charging step of Theorem 3.3 on a normalized schedule: interior groups are paid by
    batch delay and the remaining groups by movement, each segment counted at most twice. -/
theorem normalized_certificate_le {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (gs : List CertificateGroup) (hw : ValidFamily I gs) (hcover : realGroupIds gs = I.ids)
    (τ : Schedule n) (hτ : Feasible I τ) (hN : Normalized I τ) :
    certificateSum gs ≤ delay I τ + 2 * movement τ := by sorry

end BatchMaxService.Metric
