-- Prove2me | Theorems.hex_0f.hex_2b.Thm_ApollonianDescartesCaseyGeometry_archimedes_twin_circles_equal_radius_and_altitude
-- name    : ApollonianDescartesCaseyGeometry.archimedes_twin_circles_equal_radius_and_altitude
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:17.313763+00:00
-- url     : https://prove2.me/theorems/0f2b2c9f-db38-5568-bc68-02b5094ce333
-- title:
--   Archimedes twin circles equal radius and altitude: **Theorem 18** (`archimedes_twin_circles_equal_radius_and_altitude`):
-- statement:
--   **Theorem 18** (`archimedes_twin_circles_equal_radius_and_altitude`):
--       Exact cleared polynomial proof of Archimedes' Twin Circles Theorem in an arbelos of
--       diameters `a, b`: both left and right twin circles share the identical radius
--       `r_A = a*b / (2*(a+b))` (tangent to the dividing line `x = a`, the outer semicircle, and
--       their respective inner semicircles), with exact squared altitudes `y_L^2 = a^2*b/(a+b)`,
--       `y_R^2 = a*b^2/(a+b)`, and `y_L^2 + y_R^2 = a*b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.archimedes_twin_circles_equal_radius_and_altitude` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L719-L738

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.archimedes_twin_circles_equal_radius_and_altitude (a b : Int) :
    let S := a + b;
    let rA := a * b;
    let xL := 2 * a * S - rA;
    let yL2 := 4 * a ^ 2 * b * S;
    let xR := 2 * a * S + rA;
    let yR2 := 4 * a * b ^ 2 * S;
    (xL - a * S) ^ 2 + yL2 = (a * S + rA) ^ 2 ∧
    (xL - S ^ 2) ^ 2 + yL2 = (S ^ 2 - rA) ^ 2 ∧
    (xR - (2 * a + b) * S) ^ 2 + yR2 = (b * S + rA) ^ 2 ∧
    (xR - S ^ 2) ^ 2 + yR2 = (S ^ 2 - rA) ^ 2 ∧
    yL2 + yR2 = 4 * a * b * S ^ 2 := by sorry
