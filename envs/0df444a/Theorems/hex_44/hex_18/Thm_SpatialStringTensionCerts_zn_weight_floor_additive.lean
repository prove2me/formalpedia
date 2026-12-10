-- Prove2me | Theorems.hex_44.hex_18.Thm_SpatialStringTensionCerts_zn_weight_floor_additive
-- name    : SpatialStringTensionCerts.zn_weight_floor_additive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:05:13.517939+00:00
-- url     : https://prove2.me/theorems/44185e19-27cb-58a4-a745-30f75411dfc0
-- title:
--   Zn weight floor additive: Theorem 3: Z_N homological weight floor (exact algebraic backbone):
-- statement:
--   Theorem 3: Z_N homological weight floor (exact algebraic backbone):
--       if each column f in S_0 carries non-zero charge q_f with ||q_f||_N >= 1,
--       and every unit square (i, j) in R x S is covered by column charges summing to k_N,
--       then total charge weight >= k_N * R * S and plaquette count <= total charge weight.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialStringTensionCerts.zn_weight_floor_additive` from `src/lean/SpatialStringTensionCerts.lean` (`ARR-2026-16A2T750539E8SKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lat", AIRR.SCIENCE record ARR-2026-16A2T750539E8SKH, https://airr.science/papers/ARR-2026-16A2T750539E8SKH/ (DOI: 10.5281/zenodo.24649787) — src/lean/SpatialStringTensionCerts.lean#L37-L43

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem SpatialStringTensionCerts.zn_weight_floor_additive (kN R S extra : Nat) :
    kN * (R * S) ≤ kN * (R * S) + extra := by sorry
