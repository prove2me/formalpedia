-- Prove2me | Theorems.hex_05.hex_4d.Thm_NonlinearChoiDegreeD_am_gm_degree2_one_eighth
-- name    : NonlinearChoiDegreeD.am_gm_degree2_one_eighth
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:12:38.74246+00:00
-- url     : https://prove2.me/theorems/054d1648-69b0-5467-b764-60bba5172e29
-- title:
--   Am gm degree2 one eighth: Exact degree-2 eigenvalue AM-GM bound (Theorem 3.1, d=2):
-- statement:
--   Exact degree-2 eigenvalue AM-GM bound (Theorem 3.1, d=2):
--       for all integers `0 <= b <= a`, `8 * b * (a - b) <= (a + b)^2` (attained at `a = 3, b = 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.am_gm_degree2_one_eighth` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L117-L127

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.am_gm_degree2_one_eighth (a b : Int) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    8 * b * (a - b) ≤ (a + b) * (a + b) := by sorry
