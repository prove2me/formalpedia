-- Prove2me | Theorems.hex_2d.hex_41.Thm_RleRelaxationV3_rayleigh_int_bound_and_unique
-- name    : RleRelaxationV3.rayleigh_int_bound_and_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:53.570747+00:00
-- url     : https://prove2.me/theorems/2d41401d-281d-52fc-9396-d0c99fa5c7e0
-- title:
--   Rayleigh int bound and unique (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.rayleigh_int_bound_and_unique` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L741-L762

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.rayleigh_int_bound_and_unique (x1 x2 x3 D num den : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D)
    (hnum : num = 25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1))
    (hden : den = 25 * (D * D)) :
    225 * den ≤ 1156 * num ∧
    (225 * den = 1156 * num → 102 * x1 = 25 * D ∧ 102 * x2 = 25 * D ∧ 102 * x3 = 25 * D) := by sorry
