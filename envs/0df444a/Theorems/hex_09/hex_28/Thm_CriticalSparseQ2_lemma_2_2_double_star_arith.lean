-- Prove2me | Theorems.hex_09.hex_28.Thm_CriticalSparseQ2_lemma_2_2_double_star_arith
-- name    : CriticalSparseQ2.lemma_2_2_double_star_arith
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:16.76575+00:00
-- url     : https://prove2.me/theorems/09281514-9cf6-5fee-a15a-2c8fcbd73af0
-- title:
--   Lemma 2 2 double star arith: **Lemma 2.2(a) Arithmetic (Double-Star Edge Saturation):**
-- statement:
--   **Lemma 2.2(a) Arithmetic (Double-Star Edge Saturation):**
--       If a graph `H` on `n` vertices has `e = n - 2` edges, and edge `uv` has
--       `c_union ≥ n - 3` other vertices in `N_H(u) ∪ N_H(v) \ {u, v}` with `c_both`
--       common neighbors in `H` and `e_out` edges not incident to `{u, v}`,
--       then `c_both = 0` and `e_out = 0` (so `H = S(a, b) ⊔ K_1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_2_double_star_arith` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L243-L253

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_2_double_star_arith (n c_union c_both e_out : Nat)
    (hn : 4 ≤ n)
    (hunion : n - 3 ≤ c_union)
    (hcount : 1 + c_union + c_both + e_out ≤ n - 2) :
    c_union = n - 3 ∧ c_both = 0 ∧ e_out = 0 := by sorry
