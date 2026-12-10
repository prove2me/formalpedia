-- Prove2me | Theorems.hex_43.hex_f3.Thm_YmActionUniversality_succ_mul_pure
-- name    : YmActionUniversality.succ_mul_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:46:21.855306+00:00
-- url     : https://prove2.me/theorems/43f33cb8-e146-5388-978b-3f7e66f0e8ee
-- title:
--   Succ mul pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.succ_mul_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L44-L52

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.succ_mul_pure (a b : Nat) : Nat.succ a * b = a * b + b := by sorry
