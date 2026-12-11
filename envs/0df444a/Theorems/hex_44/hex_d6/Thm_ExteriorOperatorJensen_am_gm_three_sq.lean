-- Prove2me | Theorems.hex_44.hex_d6.Thm_ExteriorOperatorJensen_am_gm_three_sq
-- name    : ExteriorOperatorJensen.am_gm_three_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:05:19.448657+00:00
-- url     : https://prove2.me/theorems/44d6cf45-88ed-52f7-8e2c-cc2297059c67
-- title:
--   Am gm three sq (ARR-2026-1PNT6T3FZ49QC8WS)
-- statement:
--   Formalized theorem `ExteriorOperatorJensen.am_gm_three_sq` from **Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits Mixed Discriminant Inequalities** (`ARR-2026-1PNT6T3FZ49QC8WS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L35-L39

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.am_gm_three_sq (a b c : Int) : a * b + b * c + c * a ≤ a * a + b * b + c * c := by sorry
