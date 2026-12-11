-- Prove2me | Theorems.hex_05.hex_5d.Thm_ExteriorOperatorJensen_high_deviation_quarter_bound
-- name    : ExteriorOperatorJensen.high_deviation_quarter_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:36.96526+00:00
-- url     : https://prove2.me/theorems/055dc484-1260-534a-9ee5-2b490735bfe9
-- title:
--   High deviation quarter bound: Exact high-deviation stability threshold check: for n >= 2,
-- statement:
--   Exact high-deviation stability threshold check: for n >= 2,
--       if F >= 2*L and L >= 0 then F/2 - L/2 >= F/4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.high_deviation_quarter_bound` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L639-L643

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.high_deviation_quarter_bound (F L : Int) (h : 2 * L ≤ F) :
    F ≤ 2 * F - 2 * L := by sorry
