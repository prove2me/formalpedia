-- Prove2me | Theorems.hex_48.hex_29.Thm_BiasedGraphLorentzianWall_simplex_squared_edge_length_eq_wall
-- name    : BiasedGraphLorentzianWall.simplex_squared_edge_length_eq_wall
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:06.467155+00:00
-- url     : https://prove2.me/theorems/48291c2e-2cdb-54df-bc47-4799ce629d66
-- title:
--   Simplex squared edge length eq wall: Theorem 3.1 (Simplex squared edge length equals the Lorentzian wall `2r / (r - 1)`):
-- statement:
--   Theorem 3.1 (Simplex squared edge length equals the Lorentzian wall `2r / (r - 1)`):
--       For the regular `(r-1)`-simplex inscribed in the unit sphere `S^{r-2}`, the pairwise inner
--       product is `g = -1 / (r - 1)`, so the cleared squared distance `||u_i - u_j||^2 = 2 - 2g`
--       satisfies `(r - 1) * 2 - 2 * (-1) = 2 * r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.simplex_squared_edge_length_eq_wall` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L95-L101

theorem BiasedGraphLorentzianWall.simplex_squared_edge_length_eq_wall (r : Int) :
    (r - 1) * 2 - 2 * (-1) = 2 * r := by sorry
