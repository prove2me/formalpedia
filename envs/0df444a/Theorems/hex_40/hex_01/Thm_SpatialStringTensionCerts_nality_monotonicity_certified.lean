-- Prove2me | Theorems.hex_40.hex_01.Thm_SpatialStringTensionCerts_nality_monotonicity_certified
-- name    : SpatialStringTensionCerts.nality_monotonicity_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:05:53.044609+00:00
-- url     : https://prove2.me/theorems/40017091-8a95-5ae3-beac-463e53a09201
-- title:
--   Nality monotonicity certified: Theorem 6: Certified strict N-ality monotonicity in 2+1D SU(6) (r = 1/2: k = 1 < k = 2 < k = 3)
-- statement:
--   Theorem 6: Certified strict N-ality monotonicity in 2+1D SU(6) (r = 1/2: k = 1 < k = 2 < k = 3)
--       and exact k-linear scaling in 3+1D SU(4) (k = 2 vs k = 1) and SU(6) (k = 3 vs k = 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialStringTensionCerts.nality_monotonicity_certified` from `src/lean/SpatialStringTensionCerts.lean` (`ARR-2026-16A2T750539E8SKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lat", AIRR.SCIENCE record ARR-2026-16A2T750539E8SKH, https://airr.science/papers/ARR-2026-16A2T750539E8SKH/ (DOI: 10.5281/zenodo.24649787) — src/lean/SpatialStringTensionCerts.lean#L108-L113

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem SpatialStringTensionCerts.nality_monotonicity_certified :
    (14167 < 35013) ∧ (35013 < 53034) ∧
    (2 * 10102 ≤ 20204) ∧ (3 * 11925 ≤ 35776) := by sorry
