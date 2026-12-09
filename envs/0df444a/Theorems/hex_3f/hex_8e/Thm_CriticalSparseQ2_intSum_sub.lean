-- Prove2me | Theorems.hex_3f.hex_8e.Thm_CriticalSparseQ2_intSum_sub
-- name    : CriticalSparseQ2.intSum_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:26:37.126308+00:00
-- url     : https://prove2.me/theorems/3f8e5f6b-860c-5ba9-aa0a-bfdc07928cbf
-- title:
--   Int Sum sub (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_sub` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L48-L54

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_sub : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun k => f k - g k) = intSum m f - intSum m g := by sorry
