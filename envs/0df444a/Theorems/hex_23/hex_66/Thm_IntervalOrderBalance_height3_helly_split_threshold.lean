-- Prove2me | Theorems.hex_23.hex_66.Thm_IntervalOrderBalance_height3_helly_split_threshold
-- name    : IntervalOrderBalance.height3_helly_split_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:41.172129+00:00
-- url     : https://prove2.me/theorems/23664525-6ae9-5670-888f-735394a25a37
-- title:
--   Height3 helly split threshold: Theorem 4(b) (Helly Split Pigeonhole Threshold for Height-3 Interval Orders):
-- statement:
--   Theorem 4(b) (Helly Split Pigeonhole Threshold for Height-3 Interval Orders):
--       For any Helly split point tStar in {2, ..., m - 1} and middle-layer size s,
--       if m >= 4 * s + 4, then either [tStar, m - 1] has length >= 2*s + 2 or
--       [2, tStar] has length >= 2*s + 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.height3_helly_split_threshold` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L608-L615

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.height3_helly_split_threshold (m tStar s : Nat)
    (ht_lo : 2 ≤ tStar) (_ht_hi : tStar ≤ m - 1) (hm : 4 * s + 4 ≤ m) :
    2 * s + 2 ≤ m - tStar ∨ 2 * s + 2 ≤ tStar - 1 := by sorry
