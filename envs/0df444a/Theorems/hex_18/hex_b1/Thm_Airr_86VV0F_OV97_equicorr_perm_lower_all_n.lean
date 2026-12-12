-- Prove2me | Theorems.hex_18.hex_b1.Thm_Airr_86VV0F_OV97_equicorr_perm_lower_all_n
-- name    : Airr_86VV0F.OV97.equicorr_perm_lower_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:37:01.190563+00:00
-- url     : https://prove2.me/theorems/18b16592-4cb1-5a4f-ad4a-0080ddd71a22
-- title:
--   Equicorr perm lower all n: UNCONDITIONAL ALL-n >= 3 LOWER BOUND (Theorem 4.2(b)):
-- statement:
--   UNCONDITIONAL ALL-n >= 3 LOWER BOUND (Theorem 4.2(b)):
--       2n(n-1)/(4n-3) <= per(Y_n) / bar_Phi_2(Y_n) for EVERY n >= 3 (exact at n = 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_86VV0F.OV97.equicorr_perm_lower_all_n` from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L972-L1017

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.equicorr_perm_lower_all_n (n : Nat) (hn : 3 ≤ n) :
    2 * (n : Int) * ((n : Int) - 1) * (n : Int) ^ (n - 2) ≤
      (4 * (n : Int) - 3) * ((n : Int) - 1) * scaledI (n : Int) (n - 2) := by sorry
