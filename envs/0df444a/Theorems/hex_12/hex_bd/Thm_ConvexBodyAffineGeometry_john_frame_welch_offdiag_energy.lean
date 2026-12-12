-- Prove2me | Theorems.hex_12.hex_bd.Thm_ConvexBodyAffineGeometry_john_frame_welch_offdiag_energy
-- name    : ConvexBodyAffineGeometry.john_frame_welch_offdiag_energy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:42:24.90467+00:00
-- url     : https://prove2.me/theorems/12bda04c-cfa6-5f27-bfc4-86fd1e9240c1
-- title:
--   John frame welch offdiag energy: Theorem 2.1(b1): Structural list induction proving BOTH Cauchy-Schwarz
-- statement:
--   Theorem 2.1(b1): Structural list induction proving BOTH Cauchy-Schwarz
--       (length cs)*sum(c_i^2) >= (sum c_i)^2 AND the John-frame off-diagonal Gram energy ceiling
--       m*(d - S2) <= d*(m - d) for d = sum(c_i), S2 = sum(c_i^2), m = length cs.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.john_frame_welch_offdiag_energy` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L177-L188

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.john_frame_welch_offdiag_energy (cs : List Int) :
    let d := sumL cs
    let S2 := sumSqL cs
    let m : Int := (cs.length : Int)
    d ^ 2 ≤ m * S2 ∧ m * (d - S2) ≤ d * (m - d) := by sorry
