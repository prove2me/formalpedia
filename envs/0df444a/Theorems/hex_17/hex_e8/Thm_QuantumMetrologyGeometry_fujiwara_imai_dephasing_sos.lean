-- Prove2me | Theorems.hex_17.hex_e8.Thm_QuantumMetrologyGeometry_fujiwara_imai_dephasing_sos
-- name    : QuantumMetrologyGeometry.fujiwara_imai_dephasing_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:04.371467+00:00
-- url     : https://prove2.me/theorems/17e84d13-ef2a-540a-8b40-ee0a0eac3a98
-- title:
--   Fujiwara imai dephasing sos (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_dephasing_sos` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L271-L277

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_dephasing_sos (N q u : Int) :
    let den := 1 + (N - 1) * q * q
    let obj := N * (1 + u * u + 2 * q * u) + N * (N - 1) * (1 + q * u) * (1 + q * u)
    den * obj - N * N * (1 - q * q) =
      N * (den * u + N * q) * (den * u + N * q) := by sorry
