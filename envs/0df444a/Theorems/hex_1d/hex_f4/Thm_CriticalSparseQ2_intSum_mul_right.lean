-- Prove2me | Theorems.hex_1d.hex_f4.Thm_CriticalSparseQ2_intSum_mul_right
-- name    : CriticalSparseQ2.intSum_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:26:52.77359+00:00
-- url     : https://prove2.me/theorems/1df43cc6-3fd6-55f9-965b-9fbe30807111
-- title:
--   Int Sum mul right (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_mul_right` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L63-L68

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_mul_right : ∀ (m : Nat) (f : Nat → Int) (c : Int),
    intSum m (fun k => f k * c) = intSum m f * c := by sorry
