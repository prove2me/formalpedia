-- Prove2me | Theorems.hex_47.hex_ec.Thm_QuantumMetrologyGeometry_fujiwara_imai_depolarizing_sos
-- name    : QuantumMetrologyGeometry.fujiwara_imai_depolarizing_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:10.138974+00:00
-- url     : https://prove2.me/theorems/47ec291e-b10e-5647-8ce8-49593477bfce
-- title:
--   Fujiwara imai depolarizing sos (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_depolarizing_sos` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L279-L290

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_depolarizing_sos (N b p q u v : Int) :
    let w := 2 * b - p
    let D1 := 2 * b + (N - 1) * w
    let D2 := D1 * p + (N - 1) * q * q
    let obj :=
      2 * N * b * ((1 + u * u) * p + 2 * u * q + w * v * v) +
      N * (N - 1) * (p + u * q - w * v) * (p + u * q - w * v)
    D1 * D2 * obj - 4 * N * N * b * b * D1 * (p * p - q * q) =
      N * D2 * w * (D1 * v - (N - 1) * (p + u * q)) * (D1 * v - (N - 1) * (p + u * q)) +
      2 * N * b * (D2 * u + 2 * N * b * q) * (D2 * u + 2 * N * b * q) := by sorry
