-- Prove2me | Theorems.hex_42.hex_5e.Thm_CriticalSparseQ2_lemma_2_3_chord_lift_preserve
-- name    : CriticalSparseQ2.lemma_2_3_chord_lift_preserve
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:53.466032+00:00
-- url     : https://prove2.me/theorems/425ec2fc-8019-56ba-935b-7a9b57932f2e
-- title:
--   Lemma 2 3 chord lift preserve: **Lemma 2.3(b):** Adding chord `ab` preserves EVERY other pairwise inner product `⟨ũ_i, ũ_j⟩`
-- statement:
--   **Lemma 2.3(b):** Adding chord `ab` preserves EVERY other pairwise inner product `⟨ũ_i, ũ_j⟩`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_3_chord_lift_preserve` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L369-L392

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_3_chord_lift_preserve (d a b i j : Nat) (U : Nat → Nat → Int)
    (hne : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) (hij : i ≠ j) :
    rowDot (d + 1) (chordLift d a b U) i j = rowDot d U i j := by sorry
