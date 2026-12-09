-- Prove2me | Theorems.hex_24.hex_05.Thm_CriticalSparseQ2_int_sq_nonneg
-- name    : CriticalSparseQ2.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:10.60416+00:00
-- url     : https://prove2.me/theorems/24055dd8-03d1-56a2-a31e-2ced2c2a70f9
-- title:
--   Int sq nonneg (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.int_sq_nonneg` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L103-L107

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
