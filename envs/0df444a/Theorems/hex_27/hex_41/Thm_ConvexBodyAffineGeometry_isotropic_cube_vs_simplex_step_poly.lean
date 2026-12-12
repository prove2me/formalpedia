-- Prove2me | Theorems.hex_27.hex_41.Thm_ConvexBodyAffineGeometry_isotropic_cube_vs_simplex_step_poly
-- name    : ConvexBodyAffineGeometry.isotropic_cube_vs_simplex_step_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:19.080512+00:00
-- url     : https://prove2.me/theorems/274170c1-e7ac-5324-aa46-70f20343b9f7
-- title:
--   Isotropic cube vs simplex step poly: Theorem 6.1(b2): Exact step-ratio certificate certifying 1/12 < L_{Delta_d}^2 for all d >= 2:
-- statement:
--   Theorem 6.1(b2): Exact step-ratio certificate certifying 1/12 < L_{Delta_d}^2 for all d >= 2:
--       evaluates g(d+1)/g(d) < 1 directly from the formula for d = 1, 2, 3 plus exact algebraic
--       domination 2*(d + 2)^2 < 3*(d + 1)^2 for all d >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.isotropic_cube_vs_simplex_step_poly` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L1059-L1069

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.isotropic_cube_vs_simplex_step_poly (d : Int) (hd : 4 ≤ d) :
    2 * (d + 2) ^ 2 < 3 * (d + 1) ^ 2 ∧
    simplexStepNum 1 < simplexStepDen 1 ∧
    simplexStepNum 2 < simplexStepDen 2 ∧
    simplexStepNum 3 < simplexStepDen 3 := by sorry
