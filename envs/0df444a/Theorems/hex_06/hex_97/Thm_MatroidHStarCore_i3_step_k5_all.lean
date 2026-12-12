-- Prove2me | Theorems.hex_06.hex_97.Thm_MatroidHStarCore_i3_step_k5_all
-- name    : MatroidHStarCore.i3_step_k5_all
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:59.738857+00:00
-- url     : https://prove2.me/theorems/06979d41-beb8-5c0b-811b-c132f9b3cdab
-- title:
--   I3 step k5 all: Exact integer certification that on `I_3 = [1, inf)` for `k = 5, n >= 412`,
-- statement:
--   Exact integer certification that on `I_3 = [1, inf)` for `k = 5, n >= 412`,
--       all lower-term (`d >= 1/2`) and CH-term (`j <= 4, d = 1`) step ratios squared are `< 1 + d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.i3_step_k5_all` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L782-L827

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.i3_step_k5_all (n : Nat) (hn : 412 ≤ n) :
    2 * (n + 1) ^ 2 < 3 * n ^ 2 ∧
    (n + 1) ^ 2 < 2 * (n - 3) ^ 2 ∧
    (n + 1) * (n - 5) * ((n + 1) * (n - 5)) < 2 * ((n - 3) * (n - 9) * ((n - 3) * (n - 9))) := by sorry
