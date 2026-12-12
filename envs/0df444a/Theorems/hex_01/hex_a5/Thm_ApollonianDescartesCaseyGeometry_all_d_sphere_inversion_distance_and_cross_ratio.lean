-- Prove2me | Theorems.hex_01.hex_a5.Thm_ApollonianDescartesCaseyGeometry_all_d_sphere_inversion_distance_and_cross_ratio
-- name    : ApollonianDescartesCaseyGeometry.all_d_sphere_inversion_distance_and_cross_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:30.499933+00:00
-- url     : https://prove2.me/theorems/01a52221-e47e-5266-a636-a1491e137142
-- title:
--   All d sphere inversion distance and cross ratio: **Theorem 9** (`all_d_sphere_inversion_distance_and_cross_ratio`):
-- statement:
--   **Theorem 9** (`all_d_sphere_inversion_distance_and_cross_ratio`):
--       Universal all-dimension `d : Nat` sphere inversion distance law (cleared of `‖x‖^2*‖y‖^2`):
--       for `x* = (R^2/‖x‖^2)*x`, `y* = (R^2/‖y‖^2)*y`,
--       `∑_{i=1}^d (R^2*‖y‖^2*x_i - R^2*‖x‖^2*y_i)^2 = R^4 * ‖x‖^2 * ‖y‖^2 * ‖x - y‖^2`,
--       certifying exact invariance of the squared absolute cross-ratio in every dimension `d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.all_d_sphere_inversion_distance_and_cross_ratio` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L406-L436

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.all_d_sphere_inversion_distance_and_cross_ratio
    (x y : Nat → Int) (R : Int) (d : Nat) :
    let nx := sum1 (fun i => x i ^ 2) d;
    let ny := sum1 (fun i => y i ^ 2) d;
    sum1 (fun i => (R ^ 2 * ny * x i - R ^ 2 * nx * y i) ^ 2) d
      = R ^ 4 * nx * ny * sum1 (fun i => (x i - y i) ^ 2) d := by sorry
