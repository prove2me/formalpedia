-- Prove2me | Theorems.hex_0b.hex_db.Thm_ExteriorOperatorJensen_newton_d5_r2_exact
-- name    : ExteriorOperatorJensen.newton_d5_r2_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:05:31.333653+00:00
-- url     : https://prove2.me/theorems/0bdbe1a3-f1be-52fb-9eb7-97caf6197d38
-- title:
--   Newton d5 r2 exact: Exact Newton inequality for m = 3 variables (d = 5, r = 2):
-- statement:
--   Exact Newton inequality for m = 3 variables (d = 5, r = 2):
--       2 * (u1 + u2 + u3)^2 <= 3 * ((u1 + u2 + u3)^2 - (u1*u2 + u2*u3 + u3*u1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.newton_d5_r2_exact` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L138-L153

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.newton_d5_r2_exact (u1 u2 u3 : Int) :
    2 * ((u1 + u2 + u3) * (u1 + u2 + u3))
      ≤ 3 * ((u1 + u2 + u3) * (u1 + u2 + u3) - (u1 * u2 + u2 * u3 + u3 * u1)) := by sorry
