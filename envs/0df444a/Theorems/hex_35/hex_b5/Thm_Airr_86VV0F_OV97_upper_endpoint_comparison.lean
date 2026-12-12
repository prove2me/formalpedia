-- Prove2me | Theorems.hex_35.hex_b5.Thm_Airr_86VV0F_OV97_upper_endpoint_comparison
-- name    : Airr_86VV0F.OV97.upper_endpoint_comparison
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:55.417671+00:00
-- url     : https://prove2.me/theorems/35b57159-43dc-516c-9d13-140571ff581a
-- title:
--   Upper endpoint comparison (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.upper_endpoint_comparison` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1283-L1308

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.upper_endpoint_comparison (n : Int) :
    (4 * n - 1) * denU n (n - 2) - 8 * (n - 1) * numU n (n - 2) = n - 10 := by sorry
