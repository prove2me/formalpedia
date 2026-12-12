-- Prove2me | Theorems.hex_37.hex_87.Thm_ConvexBodyAffineGeometry_mahler_lp_kernel_series_positivity
-- name    : ConvexBodyAffineGeometry.mahler_lp_kernel_series_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:04.784825+00:00
-- url     : https://prove2.me/theorems/3787eb57-1916-5851-b6db-02e9727eedf8
-- title:
--   Mahler lp kernel series positivity: Theorem 3.1(a1): Genuine Nat induction proving d < d^k for all d >= 2, k >= 2,
-- statement:
--   Theorem 3.1(a1): Genuine Nat induction proving d < d^k for all d >= 2, k >= 2,
--       certifying termwise strict positivity of e^{d*y} - 1 - d*(e^y - 1) = sum_{k>=2} (d^k - d)/k! * y^k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.mahler_lp_kernel_series_positivity` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L238-L254

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.mahler_lp_kernel_series_positivity :
    ∀ (d k : Nat), 2 ≤ d → 2 ≤ k → d < d ^ k := by sorry
