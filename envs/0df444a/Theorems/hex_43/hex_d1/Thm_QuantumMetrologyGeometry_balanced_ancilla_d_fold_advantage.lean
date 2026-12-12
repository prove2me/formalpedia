-- Prove2me | Theorems.hex_43.hex_d1.Thm_QuantumMetrologyGeometry_balanced_ancilla_d_fold_advantage
-- name    : QuantumMetrologyGeometry.balanced_ancilla_d_fold_advantage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:56.566898+00:00
-- url     : https://prove2.me/theorems/43d1c535-169e-5d42-a8f4-ee718950cfe4
-- title:
--   Balanced ancilla d fold advantage (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.balanced_ancilla_d_fold_advantage` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L402-L409

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.balanced_ancilla_d_fold_advantage
    (d a b : Int) (hd : 2 ≤ d) (ha : 0 < a) (hab : a < b) :
    0 < 2 * (b - a) + d * d * a ∧
    2 * (b - a) + d * d * a < d * ((d - 2) * a + 2 * b) ∧
    d * ((d - 2) * a + 2 * b) - (2 * (b - a) + d * d * a) = 2 * (d - 1) * (b - a) := by sorry
