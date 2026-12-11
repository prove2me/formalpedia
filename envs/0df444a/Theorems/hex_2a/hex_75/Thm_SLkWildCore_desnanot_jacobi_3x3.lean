-- Prove2me | Theorems.hex_2a.hex_75.Thm_SLkWildCore_desnanot_jacobi_3x3
-- name    : SLkWildCore.desnanot_jacobi_3x3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:15:10.544339+00:00
-- url     : https://prove2.me/theorems/2a759e36-8295-5b4c-8c2d-f5f90cc1267e
-- title:
--   Desnanot jacobi 3x3: Exact Desnanot-Jacobi (Dodgson condensation) identity for any 3x3 integer matrix
-- statement:
--   Exact Desnanot-Jacobi (Dodgson condensation) identity for any 3x3 integer matrix.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.desnanot_jacobi_3x3` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L21-L64

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.desnanot_jacobi_3x3 (a b c d e f g h i : Int) :
    e * det3 a b c d e f g h i =
      det2 a b d e * det2 e f h i - det2 b c e f * det2 d e g h := by sorry
