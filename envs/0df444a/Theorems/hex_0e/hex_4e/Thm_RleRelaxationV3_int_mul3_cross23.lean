-- Prove2me | Theorems.hex_0e.hex_4e.Thm_RleRelaxationV3_int_mul3_cross23
-- name    : RleRelaxationV3.int_mul3_cross23
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:56.42513+00:00
-- url     : https://prove2.me/theorems/0e4e5e09-3b77-5ef6-aaaf-085933f3b8f7
-- title:
--   Int mul3 cross23 (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_mul3_cross23` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L770-L771

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_mul3_cross23 (a2 a3 d1 d2 d3 : Int) :
    (a2 * d1 * d3) * (a3 * d1 * d2) = a2 * a3 * d2 * d3 * (d1 * d1) := by sorry
