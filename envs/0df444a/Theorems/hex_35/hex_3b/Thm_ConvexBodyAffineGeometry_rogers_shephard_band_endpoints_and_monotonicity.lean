-- Prove2me | Theorems.hex_35.hex_3b.Thm_ConvexBodyAffineGeometry_rogers_shephard_band_endpoints_and_monotonicity
-- name    : ConvexBodyAffineGeometry.rogers_shephard_band_endpoints_and_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:30.809813+00:00
-- url     : https://prove2.me/theorems/353b0f23-bce5-5bb6-bdfe-69081740e6f5
-- title:
--   Rogers shephard band endpoints and monotonicity: Theorem 4.1(b2): Exact endpoints and strict monotonicity of the iterated-pyramid Rogers-Shephard
-- statement:
--   Theorem 4.1(b2): Exact endpoints and strict monotonicity of the iterated-pyramid Rogers-Shephard
--       hierarchy: R_{n,0} = 2^n, R_{n,n} = R_{n,n-1} = C(2n,n), and R_{n,k} < R_{n,k+1} for k + 1 < n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.rogers_shephard_band_endpoints_and_monotonicity` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L549-L619

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.rogers_shephard_band_endpoints_and_monotonicity (n : Nat) (hn : 1 ≤ n) :
    rsBand n 0 = 2 ^ n ∧
    rsBand n n = choose (2 * n) n ∧
    rsBand n (n - 1) = choose (2 * n) n ∧
    (∀ k, k + 1 < n → rsBand n k < rsBand n (k + 1)) := by sorry
