-- Prove2me | Theorems.hex_32.hex_cf.Thm_CriticalSparseQ2_lemma_2_2_clique_threshold_ge6
-- name    : CriticalSparseQ2.lemma_2_2_clique_threshold_ge6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:22.174187+00:00
-- url     : https://prove2.me/theorems/32cfc3c9-e601-5701-bd64-93a4ddc544da
-- title:
--   Lemma 2 2 clique threshold ge6: **Lemma 2.2(b) Arithmetic (Exact Clique-Rank Threshold at `n ≥ 6`):**
-- statement:
--   **Lemma 2.2(b) Arithmetic (Exact Clique-Rank Threshold at `n ≥ 6`):**
--       At `e(H) = n - 2`, a clique `K_s ⊆ H` satisfies `s*(s-1) ≤ 2*(n-2)`,
--       which forces `2*s ≤ n` (i.e., `s ≤ ⌊n/2⌋`) for EVERY `n ≥ 6`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_2_clique_threshold_ge6` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L330-L340

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_2_clique_threshold_ge6 (n s : Nat) (hn : 6 ≤ n)
    (hedge : s * (s - 1) ≤ 2 * (n - 2)) : 2 * s ≤ n := by sorry
