-- Prove2me | Theorems.hex_34.hex_05.Thm_YmActionUniversality_add_mul_pure
-- name    : YmActionUniversality.add_mul_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:46:29.802849+00:00
-- url     : https://prove2.me/theorems/34059a91-57f5-5509-9a41-034b4e6bc8ac
-- title:
--   Add mul pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.add_mul_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L61-L71

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.add_mul_pure (a b c : Nat) : (a + b) * c = a * c + b * c := by sorry
