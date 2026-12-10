-- Prove2me | Theorems.hex_25.hex_5b.Thm_YmActionUniversality_mul_comm_pure
-- name    : YmActionUniversality.mul_comm_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:46:39.74051+00:00
-- url     : https://prove2.me/theorems/255b12a1-ba7b-534a-ab65-b383e63e91fe
-- title:
--   Mul comm pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.mul_comm_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L54-L59

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.mul_comm_pure (a b : Nat) : a * b = b * a := by sorry
