-- Prove2me | Theorems.hex_12.hex_34.Thm_MatroidHStarCore_foldl_range_eq_sumRange
-- name    : MatroidHStarCore.foldl_range_eq_sumRange
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:48.841069+00:00
-- url     : https://prove2.me/theorems/12341756-c502-5d7e-a3b9-6fe30399e8ef
-- title:
--   Foldl range eq sum Range (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.foldl_range_eq_sumRange` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L437-L448

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.foldl_range_eq_sumRange (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = sumRange n f := by sorry
