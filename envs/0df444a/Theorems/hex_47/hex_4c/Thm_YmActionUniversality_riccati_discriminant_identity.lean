-- Prove2me | Theorems.hex_47.hex_4c.Thm_YmActionUniversality_riccati_discriminant_identity
-- name    : YmActionUniversality.riccati_discriminant_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:47:09.589107+00:00
-- url     : https://prove2.me/theorems/474c1598-2b99-5efc-98a1-58c5759ac8a9
-- title:
--   Riccati discriminant identity: Theorem 1: Exact Riccati supersolution/subsolution parameter ordering
-- statement:
--   Theorem 1: Exact Riccati supersolution/subsolution parameter ordering
--       (2*nu - 1) * (2*nu + 1) + 1 = 4 * nu^2 for all nu = n + 1 >= 1,
--       written without subtraction as (2n+1)*(2n+3) + 1 = 4*(n+1)*(n+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmActionUniversality.riccati_discriminant_identity` from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L110-L138

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.riccati_discriminant_identity (n : Nat) :
    (2 * n + 1) * (2 * n + 3) + 1 = 4 * (n + 1) * (n + 1) := by sorry
