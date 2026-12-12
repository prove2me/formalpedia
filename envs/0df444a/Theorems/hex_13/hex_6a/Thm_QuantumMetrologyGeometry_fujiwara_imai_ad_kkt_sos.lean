-- Prove2me | Theorems.hex_13.hex_6a.Thm_QuantumMetrologyGeometry_fujiwara_imai_ad_kkt_sos
-- name    : QuantumMetrologyGeometry.fujiwara_imai_ad_kkt_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:30.997899+00:00
-- url     : https://prove2.me/theorems/136a69e3-0d09-5465-a44c-8a320b6fe829
-- title:
--   Fujiwara imai ad kkt sos (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_ad_kkt_sos` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L303-L321

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_ad_kkt_sos (N g b u : Int) (hN : 2 ≤ N) :
    let den := 4 * b + (N - 4) * g
    let quad :=
      (4 * b - 3 * g) * u * u - 4 * (b - g) * u * b + (b - g) * b * b +
      (N - 1) * g * u * u
    -- (1) Exact 1D SOS optimality along active line b1 = u
    den * quad - N * g * (b - g) * b * b =
      (den * u - 2 * (b - g) * b) * (den * u - 2 * (b - g) * b) ∧
    -- (2) Unique KKT multiplier tau = (N - 2) / (2*(N - 1)) in [0, 1/2)
    0 ≤ N - 2 ∧ N - 2 < 2 * (N - 1) ∧
    -- (3) Exact 2D KKT stationarity (d_u = 0, d_v = 0), active constraint b1 = u*, and strict gap a1 - a0
    -2 * (b - g) * (den - 2 * (b - g)) + 2 * (b - g) * (N * b - (N - 2) * (b - g)) = 0 ∧
    2 * g * (-(N - 2) * (b - g)) + (N - 2) * g * (2 * (b - g)) = 0 ∧
    (b - g) * (den - 2 * (b - g)) + g * (-(N - 2) * (b - g)) = b * (2 * (b - g)) ∧
    (b - g) * (den - 2 * (b - g)) * (den - 2 * (b - g)) +
      g * ((N - 2) * (b - g)) * ((N - 2) * (b - g)) -
      b * (2 * (b - g)) * (2 * (b - g)) = N * N * g * (b - g) * b := by sorry
