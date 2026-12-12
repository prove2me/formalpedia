-- Prove2me | Theorems.hex_07.hex_70.Thm_ApollonianDescartesCaseyGeometry_descartes_d2_vieta_involution_and_discriminant
-- name    : ApollonianDescartesCaseyGeometry.descartes_d2_vieta_involution_and_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:09:29.619481+00:00
-- url     : https://prove2.me/theorems/07703a04-f3f0-5ee4-8aae-f3567ef640db
-- title:
--   Descartes d2 vieta involution and discriminant: **Theorem 1** (`descartes_d2_vieta_involution_and_discriminant`):
-- statement:
--   **Theorem 1** (`descartes_d2_vieta_involution_and_discriminant`):
--       Exact 2D Descartes Circle Theorem quadratic form `Q₂`:
--       under the Apollonian Vieta involution `b₄' = 2*(b₁+b₂+b₃) - b₄`,
--       (i) `(b₄')' = b₄`; (ii) `Q₂(b₁,b₂,b₃,b₄') = Q₂(b₁,b₂,b₃,b₄)`;
--       (iii) `b₄*b₄' + Q₂(b₁,b₂,b₃,b₄) = 2*(b₁^2+b₂^2+b₃^2) - (b₁+b₂+b₃)^2`;
--       (iv) exact discriminant `Q₂(b₁,b₂,b₃,b₄) = (b₄ - (b₁+b₂+b₃))^2 - 4*(b₁*b₂+b₂*b₃+b₃*b₁)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.descartes_d2_vieta_involution_and_discriminant` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L115-L128

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.descartes_d2_vieta_involution_and_discriminant (b1 b2 b3 b4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    2 * (b1 + b2 + b3) - b4' = b4 ∧
    descartesQ2 b1 b2 b3 b4' = descartesQ2 b1 b2 b3 b4 ∧
    b4 * b4' + descartesQ2 b1 b2 b3 b4 = 2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (b1 + b2 + b3) ^ 2 ∧
    descartesQ2 b1 b2 b3 b4 = (b4 - (b1 + b2 + b3)) ^ 2 - 4 * (b1 * b2 + b2 * b3 + b3 * b1) := by sorry
