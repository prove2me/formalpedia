-- Prove2me | Theorems.hex_44.hex_c4.Thm_QuantumMetrologyGeometry_spectral_incompatibility_weighted_list
-- name    : QuantumMetrologyGeometry.spectral_incompatibility_weighted_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:14.884886+00:00
-- url     : https://prove2.me/theorems/44c4288d-dba7-5af1-9b13-7cc0e4aee7a9
-- title:
--   Spectral incompatibility weighted list (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.spectral_incompatibility_weighted_list` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L122-L144

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.spectral_incompatibility_weighted_list
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      intAbs (sumWeightedDiff l) * (pmax + pmin) ≤ (pmax - pmin) * sumWeightedSum l := by sorry
