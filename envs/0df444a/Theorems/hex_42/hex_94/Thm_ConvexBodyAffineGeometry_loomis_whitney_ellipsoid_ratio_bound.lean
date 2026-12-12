-- Prove2me | Theorems.hex_42.hex_94.Thm_ConvexBodyAffineGeometry_loomis_whitney_ellipsoid_ratio_bound
-- name    : ConvexBodyAffineGeometry.loomis_whitney_ellipsoid_ratio_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:07.323031+00:00
-- url     : https://prove2.me/theorems/42948c94-2c3e-5eb3-b10f-5284fe61da2d
-- title:
--   Loomis whitney ellipsoid ratio bound: Theorem 5.1(b2): Explicit 3x3 SPD matrix-entry proof of Szasz diagonal equality rigidity:
-- statement:
--   Theorem 5.1(b2): Explicit 3x3 SPD matrix-entry proof of Szasz diagonal equality rigidity:
--       for any 3x3 SPD matrix B = [[a, d, e], [d, b, f], [e, f, c]] (positive diagonal, 2x2 minors, and det),
--       (det B)^2 = M_12 * M_13 * M_23 holds IF AND ONLY IF B is diagonal (d = 0, e = 0, f = 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.loomis_whitney_ellipsoid_ratio_bound` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L775-L873

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.loomis_whitney_ellipsoid_ratio_bound
    (a b c d e f : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM12 : 0 < a * b - d ^ 2) (hM13 : 0 < a * c - e ^ 2) (hM23 : 0 < b * c - f ^ 2)
    (hdet : 0 < a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)) :
    let M12 := a * b - d ^ 2
    let M13 := a * c - e ^ 2
    let M23 := b * c - f ^ 2
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    detB ^ 2 = M12 * M13 * M23 ↔ d = 0 ∧ e = 0 ∧ f = 0 := by sorry
