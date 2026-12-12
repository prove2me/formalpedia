-- Prove2me | Theorems.hex_0f.hex_8e.Thm_RleRelaxationV3_int_eq_of_sq_eq_zero
-- name    : RleRelaxationV3.int_eq_of_sq_eq_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:18.09268+00:00
-- url     : https://prove2.me/theorems/0f8eccc0-65a6-5ea4-8fe9-08801d5cfc89
-- title:
--   Int eq of sq eq zero (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_eq_of_sq_eq_zero` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L722-L730

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_eq_of_sq_eq_zero (a b : Int) (h : (a - b) * (a - b) = 0) : a = b := by sorry
