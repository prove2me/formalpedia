-- Prove2me | Theorems.hex_44.hex_b4.Thm_PermutohedronHallSharp_small_s_weights_exact
-- name    : PermutohedronHallSharp.small_s_weights_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:26:40.559326+00:00
-- url     : https://prove2.me/theorems/44b40d3d-48db-584e-b8dd-8cae64c71b7b
-- title:
--   Small s weights exact: Exact split-weight verification for `s = 2, 3, 4, 5, 6`
-- statement:
--   Exact split-weight verification for `s = 2, 3, 4, 5, 6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.small_s_weights_exact` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L173-L181

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.small_s_weights_exact :
    (116 = omegaA 2 ∧ 2 * 116 ≤ 2 * twoRhsA 1 1) ∧
    (123 + 123 = omegaA 3 ∧ 2 * 123 ≤ 3 * twoRhsA 1 2) ∧
    (124 + 144 + 124 = omegaA 4 ∧ 2 * 124 ≤ 4 * twoRhsA 1 3 ∧ 2 * 144 ≤ 6 * twoRhsA 2 2) ∧
    (145 + 140 + 140 + 145 = omegaA 5 ∧ 2 * 145 ≤ 5 * twoRhsA 1 4 ∧ 2 * 140 ≤ 10 * twoRhsA 2 3) ∧
    (240 + 120 + 30 + 120 + 240 = omegaA 6 ∧
      2 * 240 ≤ 6 * twoRhsA 1 5 ∧ 2 * 120 ≤ 15 * twoRhsA 2 4 ∧ 2 * 30 ≤ 20 * twoRhsA 3 3) := by sorry
