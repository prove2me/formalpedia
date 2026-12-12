-- Prove2me | Theorems.hex_15.hex_ab.Thm_ConvexBodyAffineGeometry_hadamard_det_2x2_exact_deficit
-- name    : ConvexBodyAffineGeometry.hadamard_det_2x2_exact_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:41:39.821827+00:00
-- url     : https://prove2.me/theorems/15ab4973-4d9d-5b4b-a232-6e763e370d1d
-- title:
--   Hadamard det 2x2 exact deficit: Theorem 5.1(a1): Explicit 2x2 symmetric matrix-entry proof of Hadamard's exact deficit
-- statement:
--   Theorem 5.1(a1): Explicit 2x2 symmetric matrix-entry proof of Hadamard's exact deficit
--       b00 * b11 - det(B) = b01^2 >= 0 with exact diagonal equality characterization (det = b00*b11 <-> b01 = 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.hadamard_det_2x2_exact_deficit` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L653-L671

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.hadamard_det_2x2_exact_deficit (b00 b01 b11 : Int) :
    let detB := b00 * b11 - b01 ^ 2
    b00 * b11 - detB = b01 ^ 2 ∧
    0 ≤ b00 * b11 - detB ∧
    (detB = b00 * b11 ↔ b01 = 0) := by sorry
