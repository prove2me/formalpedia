-- Prove2me | Theorems.hex_0e.hex_6f.Thm_QuantumMetrologyGeometry_intAbs_add_le
-- name    : QuantumMetrologyGeometry.intAbs_add_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:21:40.482476+00:00
-- url     : https://prove2.me/theorems/0e6f2eda-968b-5479-807e-f948cf47cf4f
-- title:
--   Int Abs add le (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.intAbs_add_le` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L24-L26

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.intAbs_add_le (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by sorry
