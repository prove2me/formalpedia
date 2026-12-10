-- Prove2me | Theorems.hex_24.hex_59.Thm_YmActionUniversality_mul_zero_pure
-- name    : YmActionUniversality.mul_zero_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:45:07.818472+00:00
-- url     : https://prove2.me/theorems/24599c28-6fd7-5cac-9fa6-943436c21673
-- title:
--   Mul zero pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.mul_zero_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L37-L37

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.mul_zero_pure (a : Nat) : a * 0 = 0 := by sorry
