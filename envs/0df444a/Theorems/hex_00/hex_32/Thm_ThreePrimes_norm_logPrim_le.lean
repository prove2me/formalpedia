-- Prove2me | Theorems.hex_00.hex_32.Thm_ThreePrimes_norm_logPrim_le
-- name    : ThreePrimes.norm_logPrim_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:23.454095+00:00
-- url     : https://prove2.me/theorems/003228e3-d39c-5638-b9dd-14227e8f435b
-- title:
--   Bounding the antiderivative of (log u)^j u^(−s)
-- statement:
--   Let $F_j$ be the antiderivative of $(\log u)^j u^{-s}$ (`logPrim`). If $\operatorname{Re} s \ge 1$, $|s - 1| \ge 1$ and $u \ge 1$, then
--   $$|F_j(u)| \le (j + 1)!\,(1 + \log u)^j\,u^{1 - \operatorname{Re} s}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaLogSeries.lean#L80-L126

import Mathlib
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_logPrim_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : 1 ≤ ‖s - 1‖) (j : ℕ) {u : ℝ}
    (hu : 1 ≤ u) :
    ‖logPrim s j u‖ ≤ (j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re) := by sorry
