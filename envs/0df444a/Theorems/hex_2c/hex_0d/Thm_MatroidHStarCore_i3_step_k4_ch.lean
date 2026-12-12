-- Prove2me | Theorems.hex_2c.hex_0d.Thm_MatroidHStarCore_i3_step_k4_ch
-- name    : MatroidHStarCore.i3_step_k4_ch
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:54.094235+00:00
-- url     : https://prove2.me/theorems/2c0d91dc-4e2f-53c8-b7cf-c7692c73e2d2
-- title:
--   I3 step k4 ch: Exact integer certification that on `I_3 = [1, inf)` for `k = 4, n >= 59`,
-- statement:
--   Exact integer certification that on `I_3 = [1, inf)` for `k = 4, n >= 59`,
--       every circuit-hyperplane step ratio squared (`j <= 3, d = 1`) is `< 2`:
--       `(n + 1)^2 * (n - 4)^2 < 2 * (n - 2)^2 * (n - 7)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.i3_step_k4_ch` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L751-L780

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.i3_step_k4_ch (n : Nat) (hn : 59 ≤ n) :
    (n + 1) * (n - 4) * ((n + 1) * (n - 4)) < 2 * ((n - 2) * (n - 7) * ((n - 2) * (n - 7))) := by sorry
