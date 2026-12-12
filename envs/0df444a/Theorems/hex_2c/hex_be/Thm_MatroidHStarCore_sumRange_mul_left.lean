-- Prove2me | Theorems.hex_2c.hex_be.Thm_MatroidHStarCore_sumRange_mul_left
-- name    : MatroidHStarCore.sumRange_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:12.479139+00:00
-- url     : https://prove2.me/theorems/2cbe96c7-a103-5fc0-9b6e-bcbfa5adfff5
-- title:
--   Sum Range mul left (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.sumRange_mul_left` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L466-L470

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by sorry
