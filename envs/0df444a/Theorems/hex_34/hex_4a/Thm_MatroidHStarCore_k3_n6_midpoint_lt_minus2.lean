-- Prove2me | Theorems.hex_34.hex_4a.Thm_MatroidHStarCore_k3_n6_midpoint_lt_minus2
-- name    : MatroidHStarCore.k3_n6_midpoint_lt_minus2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:33.737583+00:00
-- url     : https://prove2.me/theorems/344ac0be-ebfb-5939-9090-5bf21af6c43f
-- title:
--   K3 n6 midpoint lt minus2 (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.k3_n6_midpoint_lt_minus2` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L368-L370

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.k3_n6_midpoint_lt_minus2 (lam : Int) (hlam : lam ≤ 4) :
    -(14 - lam) < -4 := by sorry
