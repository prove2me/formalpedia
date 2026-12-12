-- Prove2me | Theorems.hex_20.hex_80.Thm_Airr_86VV0F_OV97_obstruction_val_neg
-- name    : Airr_86VV0F.OV97.obstruction_val_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:31.559062+00:00
-- url     : https://prove2.me/theorems/2080238e-493d-5696-9d28-0d7a2f1a2944
-- title:
--   Obstruction val neg (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.obstruction_val_neg` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L706-L711

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.obstruction_val_neg (m mult : Nat) (hm : 0 < m) (hmult : 0 < mult) :
    -((4 * m : Int) * (fact (4 * m) : Int) * (mult : Int)) < 0 := by sorry
