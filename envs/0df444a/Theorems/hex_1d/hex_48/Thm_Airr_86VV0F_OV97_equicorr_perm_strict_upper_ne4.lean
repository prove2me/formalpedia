-- Prove2me | Theorems.hex_1d.hex_48.Thm_Airr_86VV0F_OV97_equicorr_perm_strict_upper_ne4
-- name    : Airr_86VV0F.OV97.equicorr_perm_strict_upper_ne4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:37:19.205815+00:00
-- url     : https://prove2.me/theorems/1d48c1f1-48a6-5498-968d-6b818fdd41ac
-- title:
--   Equicorr perm strict upper ne4: STRICT upper inequality for EVERY n >= 3 with n != 4 (proving equality holds iff n = 4)
-- statement:
--   STRICT upper inequality for EVERY n >= 3 with n != 4 (proving equality holds iff n = 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_86VV0F.OV97.equicorr_perm_strict_upper_ne4` from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1356-L1389

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.equicorr_perm_strict_upper_ne4 (n : Nat) (hn : 3 ≤ n) (hne : n ≠ 4) :
    8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) < (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) := by sorry
