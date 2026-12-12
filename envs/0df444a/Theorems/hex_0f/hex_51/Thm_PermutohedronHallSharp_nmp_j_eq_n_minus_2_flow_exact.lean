-- Prove2me | Theorems.hex_0f.hex_51.Thm_PermutohedronHallSharp_nmp_j_eq_n_minus_2_flow_exact
-- name    : PermutohedronHallSharp.nmp_j_eq_n_minus_2_flow_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:35.234751+00:00
-- url     : https://prove2.me/theorems/0f51c280-a62f-5380-a2ff-2d4bd01c5984
-- title:
--   Nmp j eq n minus 2 flow exact: **Theorem 4 (Exact Closed-Form `S_n`-Invariant NMP Flow for `j = n - 2`, ALL `n >= 4`):**
-- statement:
--   **Theorem 4 (Exact Closed-Form `S_n`-Invariant NMP Flow for `j = n - 2`, ALL `n >= 4`):**
--       Cleared by `12 * (n - 1)`, setting shift `delta = 1` (i.e. `1/(12(n-1))`) on `A_end` and `B_1`:
--         - Every shifted weight is strictly positive (`2*(n-1) - 1 > 0` and `3*(n-1) - 1 > 0`),
--         - Every endpoint `b` (`t in {1, n-1}`) receives `(3*n - 7)*(n - 1) - (n - 3) = (n - 2)*(3*n - 5)`,
--         - Every interior `b` (`2 <= t <= n-2`) receives `(3*n - 8)*(n - 1) + 2 = (n - 2)*(3*n - 5)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.nmp_j_eq_n_minus_2_flow_exact` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L364-L384

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.nmp_j_eq_n_minus_2_flow_exact (n : Int) (hn : n ≥ 4) :
    (2 * (n - 1) - 1 > 0) ∧
    (3 * (n - 1) - 1 > 0) ∧
    ((3 * n - 7) * (n - 1) - (n - 3) = (n - 2) * (3 * n - 5)) ∧
    ((3 * n - 8) * (n - 1) + 2 = (n - 2) * (3 * n - 5)) := by sorry
