-- Prove2me | Theorems.hex_31.hex_23.Thm_BiasedGraphLorentzianWall_h22_z3_isolated_rs_strictly_neg_ne_3
-- name    : BiasedGraphLorentzianWall.h22_z3_isolated_rs_strictly_neg_ne_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:40.719203+00:00
-- url     : https://prove2.me/theorems/31233ab5-3c45-5f5d-bdd2-03731f454d32
-- title:
--   H22 z3 isolated rs strictly neg ne 3 (ARR-2026-19688YG9VD9R0S14)
-- statement:
--   Formalized theorem `BiasedGraphLorentzianWall.h22_z3_isolated_rs_strictly_neg_ne_3` from **The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point Real-Stability Collapse** (`ARR-2026-19688YG9VD9R0S14`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L165-L184

theorem BiasedGraphLorentzianWall.h22_z3_isolated_rs_strictly_neg_ne_3
    (a d : Int) (ha : a > 0) (hne : a ≠ 3 * d) :
    -(16 * a * a * (3 * d - a) * (3 * d - a) * (3 * d - a) * (3 * d - a)) < 0 := by sorry
