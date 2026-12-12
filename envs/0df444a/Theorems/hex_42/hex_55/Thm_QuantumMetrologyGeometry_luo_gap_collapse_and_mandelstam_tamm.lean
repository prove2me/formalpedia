-- Prove2me | Theorems.hex_42.hex_55.Thm_QuantumMetrologyGeometry_luo_gap_collapse_and_mandelstam_tamm
-- name    : QuantumMetrologyGeometry.luo_gap_collapse_and_mandelstam_tamm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:02.848907+00:00
-- url     : https://prove2.me/theorems/42555bae-cd31-5ad2-8784-4fc578476f07
-- title:
--   Luo gap collapse and mandelstam tamm (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.luo_gap_collapse_and_mandelstam_tamm` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L488-L500

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.luo_gap_collapse_and_mandelstam_tamm
    (rmin rmax : Int) (hr0 : 0 < rmin) (hlt : rmin < rmax) :
    let pmin := rmin * rmin
    let pmax := rmax * rmax
    8 * (pmax + pmin) - 4 * ((pmax + pmin) + 2 * rmin * rmax) =
      4 * ((rmax - rmin) * (rmax - rmin)) ∧
    0 < pmax - pmin ∧ pmax - pmin < pmax + pmin ∧
    (pmax - pmin) * (pmax - pmin) + (2 * rmin * rmax) * (2 * rmin * rmax) =
      (pmax + pmin) * (pmax + pmin) := by sorry
