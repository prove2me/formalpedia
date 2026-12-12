-- Prove2me | Theorems.hex_46.hex_d1.Thm_ApollonianDescartesCaseyGeometry_casey_four_by_four_tangent_determinant_heron_factorization
-- name    : ApollonianDescartesCaseyGeometry.casey_four_by_four_tangent_determinant_heron_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:54.2178+00:00
-- url     : https://prove2.me/theorems/46d18eeb-5bbb-5c78-bb69-b9997ea30b96
-- title:
--   Casey four by four tangent determinant heron factorization: **Theorem 14** (`casey_four_by_four_tangent_determinant_heron_factorization`):
-- statement:
--   **Theorem 14** (`casey_four_by_four_tangent_determinant_heron_factorization`):
--       Exact 4×4 symmetric Casey (1866) determinant Heron factorization:
--       for `T_{ij} = t_{ij}^2` (`T_{ii} = 0`) and `a = t₁₂*t₃₄`, `b = t₁₃*t₂₄`, `c = t₁₄*t₂₃`,
--       `det(T) = -(a + b + c)*(-a + b + c)*(a - b + c)*(a + b - c)`,
--       certifying that `det(T) = 0` iff one of the four signed Casey combinations vanishes.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.casey_four_by_four_tangent_determinant_heron_factorization` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L563-L579

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.casey_four_by_four_tangent_determinant_heron_factorization
    (t12 t13 t14 t23 t24 t34 : Int) :
    let a := t12 * t34;
    let b := t13 * t24;
    let c := t14 * t23;
    det4 0 (t12 ^ 2) (t13 ^ 2) (t14 ^ 2)
         (t12 ^ 2) 0 (t23 ^ 2) (t24 ^ 2)
         (t13 ^ 2) (t23 ^ 2) 0 (t34 ^ 2)
         (t14 ^ 2) (t24 ^ 2) (t34 ^ 2) 0
      = -(a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by sorry
