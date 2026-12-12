-- Prove2me | Theorems.hex_15.hex_35.Thm_ConvexBodyAffineGeometry_fact_pos
-- name    : ConvexBodyAffineGeometry.fact_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:44.413185+00:00
-- url     : https://prove2.me/theorems/15356a49-88bd-5044-bff1-7230617ce802
-- title:
--   Fact pos (ARR-2026-3TRW19RFPG9X3A1C)
-- statement:
--   Formalized theorem `ConvexBodyAffineGeometry.fact_pos` from **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L742-L744

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.fact_pos : ∀ n : Nat, 0 < fact n := by sorry
