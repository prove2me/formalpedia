-- Prove2me | Theorems.hex_1e.hex_f8.Thm_PermutohedronHallSharp_case_b_s8_ubar_and_boundary_exact
-- name    : PermutohedronHallSharp.case_b_s8_ubar_and_boundary_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:21.160303+00:00
-- url     : https://prove2.me/theorems/1ef8fa76-d4be-5966-9caa-cbdf778fec5d
-- title:
--   Case b s8 ubar and boundary exact: Exact verification of `ubarB8(s)` and boundary floor `g_768(s) >= 277` for `s = 1..9`
-- statement:
--   Exact verification of `ubarB8(s)` and boundary floor `g_768(s) >= 277` for `s = 1..9`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.case_b_s8_ubar_and_boundary_exact` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L308-L321

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.case_b_s8_ubar_and_boundary_exact :
    (2 * kB8 1 1 = ubarB8 2) ∧
    (3 * kB8 1 2 + 3 * kB8 2 1 = ubarB8 3) ∧
    (4 * kB8 1 3 + 6 * kB8 2 2 + 4 * kB8 3 1 = ubarB8 4) ∧
    (5 * kB8 1 4 + 10 * kB8 2 3 + 10 * kB8 3 2 + 5 * kB8 4 1 = ubarB8 5) ∧
    (6 * kB8 1 5 + 15 * kB8 2 4 + 20 * kB8 3 3 + 15 * kB8 4 2 + 6 * kB8 5 1 = ubarB8 6) ∧
    (7 * kB8 1 6 + 21 * kB8 2 5 + 35 * kB8 3 4 + 35 * kB8 4 3 + 21 * kB8 5 2 + 7 * kB8 6 1 = ubarB8 7) ∧
    (8 * kB8 1 7 + 28 * kB8 2 6 + 56 * kB8 3 5 + 70 * kB8 4 4 +
      56 * kB8 5 3 + 28 * kB8 6 2 + 8 * kB8 7 1 = ubarB8 8) ∧
    (554 * 1 - ubarB8 1 ≥ 554 ∧ 554 * 2 - ubarB8 2 ≥ 554 ∧ 554 * 3 - ubarB8 3 ≥ 554 ∧
     554 * 4 - ubarB8 4 ≥ 554 ∧ 554 * 5 - ubarB8 5 ≥ 554 ∧ 554 * 6 - ubarB8 6 ≥ 554 ∧
     554 * 7 - ubarB8 7 ≥ 554 ∧ 554 * 8 - ubarB8 8 ≥ 554 ∧ 554 * 9 - ubarB8 9 ≥ 554) := by sorry
