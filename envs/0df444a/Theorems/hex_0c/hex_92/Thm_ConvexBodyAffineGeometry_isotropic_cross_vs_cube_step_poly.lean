-- Prove2me | Theorems.hex_0c.hex_92.Thm_ConvexBodyAffineGeometry_isotropic_cross_vs_cube_step_poly
-- name    : ConvexBodyAffineGeometry.isotropic_cross_vs_cube_step_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:13.358227+00:00
-- url     : https://prove2.me/theorems/0c920246-207d-5802-b091-527838ad0f03
-- title:
--   Isotropic cross vs cube step poly: Theorem 6.1(b1): Exact 4-term binomial positivity polynomial certifying L_{B_1^d}^2 < 1/12
-- statement:
--   Theorem 6.1(b1): Exact 4-term binomial positivity polynomial certifying L_{B_1^d}^2 < 1/12
--       for all d >= 3 (shifted to m = d - 3 >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.isotropic_cross_vs_cube_step_poly` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L1027-L1052

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.isotropic_cross_vs_cube_step_poly (m : Nat) :
    let d : Int := (m : Int) + 3
    (d + 2) * (d + 3) * (3 * (d + 1) ^ 3 + 6 * d * (d + 1) ^ 2 + 6 * d * (d - 1) * (d + 1) + 4 * d * (d - 1) * (d - 2))
      - 18 * (d + 1) ^ 5
      = (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 ∧
    0 < (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 := by sorry
