-- Prove2me | Theorems.hex_47.hex_79.Thm_QuantumMetrologyGeometry_depolarizing_no_ancilla_variance_bound
-- name    : QuantumMetrologyGeometry.depolarizing_no_ancilla_variance_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:24:26.240296+00:00
-- url     : https://prove2.me/theorems/4779b42a-c663-53d6-84b8-4e785f15a549
-- title:
--   Depolarizing no ancilla variance bound: ! ### Theorems 18–23: Theorem 5.1 (All-s, All-(k, l) Ancilla-Assisted Depolarizing Law & Bell Suboptimality)
-- statement:
--   ! ### Theorems 18–23: Theorem 5.1 (All-s, All-(k, l) Ancilla-Assisted Depolarizing Law & Bell Suboptimality)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMetrologyGeometry.depolarizing_no_ancilla_variance_bound` from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L353-L357

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.depolarizing_no_ancilla_variance_bound (c1 c2 : Int) :
    4 * c1 * c2 ≤ (c1 + c2) * (c1 + c2) ∧
    (c1 + c2) * (c1 + c2) - 4 * c1 * c2 = (c1 - c2) * (c1 - c2) := by sorry
