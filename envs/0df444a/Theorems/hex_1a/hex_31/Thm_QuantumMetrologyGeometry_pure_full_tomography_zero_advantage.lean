-- Prove2me | Theorems.hex_1a.hex_31.Thm_QuantumMetrologyGeometry_pure_full_tomography_zero_advantage
-- name    : QuantumMetrologyGeometry.pure_full_tomography_zero_advantage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:42.93417+00:00
-- url     : https://prove2.me/theorems/1a31765c-6729-50ed-bb0d-c04dbdd5bf89
-- title:
--   Pure full tomography zero advantage (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.pure_full_tomography_zero_advantage` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L248-L252

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.pure_full_tomography_zero_advantage (d : Int) :
    let p := 2 * (d - 1)
    p * p = (d - 1) * (4 * (d - 1)) ∧ p + p = 4 * (d - 1) := by sorry
