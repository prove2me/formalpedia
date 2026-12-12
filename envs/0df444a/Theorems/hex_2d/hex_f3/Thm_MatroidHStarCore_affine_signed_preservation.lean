-- Prove2me | Theorems.hex_2d.hex_f3.Thm_MatroidHStarCore_affine_signed_preservation
-- name    : MatroidHStarCore.affine_signed_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:42.881598+00:00
-- url     : https://prove2.me/theorems/2df35052-a70a-52d8-93ca-1707b76fd3ae
-- title:
--   Affine signed preservation: Exact integer affine-linearity sign preservation: if `sgn * f(0) > 0` and
-- statement:
--   Exact integer affine-linearity sign preservation: if `sgn * f(0) > 0` and
--       `sgn * f(lamMax) > 0` for `f(lam) = a - lam * b`, then `sgn * f(lam) > 0`
--       for every `0 <= lam <= lamMax`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.affine_signed_preservation` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L374-L412

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.affine_signed_preservation (sgn a b : Int) (lam lamMax : Nat)
    (hle : lam ≤ lamMax)
    (h0 : 0 < sgn * a)
    (hmax : 0 < sgn * (a - (lamMax : Int) * b)) :
    0 < sgn * (a - (lam : Int) * b) := by sorry
