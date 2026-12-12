-- Prove2me | Theorems.hex_45.hex_71.Thm_MatroidHStarCore_sumRange_mul_right
-- name    : MatroidHStarCore.sumRange_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:18.087233+00:00
-- url     : https://prove2.me/theorems/45717bf2-b03a-5320-8c03-d8a229466cef
-- title:
--   Sum Range mul right (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.sumRange_mul_right` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L472-L476

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by sorry
