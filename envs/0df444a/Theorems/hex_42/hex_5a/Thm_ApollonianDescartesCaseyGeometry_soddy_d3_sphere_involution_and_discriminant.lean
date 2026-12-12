-- Prove2me | Theorems.hex_42.hex_5a.Thm_ApollonianDescartesCaseyGeometry_soddy_d3_sphere_involution_and_discriminant
-- name    : ApollonianDescartesCaseyGeometry.soddy_d3_sphere_involution_and_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:09:52.515814+00:00
-- url     : https://prove2.me/theorems/425af569-3cdd-5cfd-a160-530bdc836203
-- title:
--   Soddy d3 sphere involution and discriminant: **Theorem 3** (`soddy_d3_sphere_involution_and_discriminant`):
-- statement:
--   **Theorem 3** (`soddy_d3_sphere_involution_and_discriminant`):
--       Exact 3D Soddy-Gosset sphere packing quadratic form `Q₃`:
--       under the integral bowl-of-integers involution `b₅' = b₁+b₂+b₃+b₄ - b₅`,
--       (i) `(b₅')' = b₅`; (ii) `Q₃(b₁,b₂,b₃,b₄,b₅') = Q₃(b₁,b₂,b₃,b₄,b₅)`;
--       (iii) exact discriminant `2*Q₃ = (2*b₅ - S₄)^2 + 3*(b₁^2+b₂^2+b₃^2+b₄^2) - 6*∑_{i<j} b_i*b_j`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.soddy_d3_sphere_involution_and_discriminant` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L155-L169

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.soddy_d3_sphere_involution_and_discriminant (b1 b2 b3 b4 b5 : Int) :
    let S4 := b1 + b2 + b3 + b4;
    let b5' := S4 - b5;
    S4 - b5' = b5 ∧
    soddyQ3 b1 b2 b3 b4 b5' = soddyQ3 b1 b2 b3 b4 b5 ∧
    2 * soddyQ3 b1 b2 b3 b4 b5
      = (2 * b5 - S4) ^ 2 + 3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
        - 6 * (b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4) := by sorry
