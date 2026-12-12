-- Prove2me | Theorems.hex_45.hex_31.Thm_QuantumMetrologyGeometry_gill_massar_cauchy_schwarz_list
-- name    : QuantumMetrologyGeometry.gill_massar_cauchy_schwarz_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:25:03.976696+00:00
-- url     : https://prove2.me/theorems/453183a1-b24b-55df-a756-f76b61290ae5
-- title:
--   Gill massar cauchy schwarz list (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.gill_massar_cauchy_schwarz_list` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L223-L240

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.gill_massar_cauchy_schwarz_list (c : Int) (hc : 0 ≤ c) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      (Int.ofNat l.length * c) * (Int.ofNat l.length * c) ≤ sumFst l * sumSnd l := by sorry
