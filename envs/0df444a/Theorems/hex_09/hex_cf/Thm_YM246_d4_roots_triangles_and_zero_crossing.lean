-- Prove2me | Theorems.hex_09.hex_cf.Thm_YM246_d4_roots_triangles_and_zero_crossing
-- name    : YM246.d4_roots_triangles_and_zero_crossing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:37:47.983267+00:00
-- url     : https://prove2.me/theorems/09cf2334-78a3-5102-8445-2af4488702f3
-- title:
--   D4 roots triangles and zero crossing: ! ## Theorem 1: D4 Zero-Crossing Site-RP, Parity Obstruction & 11-of-12 Peelability
-- statement:
--   ! ## Theorem 1: D4 Zero-Crossing Site-RP, Parity Obstruction & 11-of-12 Peelability
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM246.d4_roots_triangles_and_zero_crossing` from `src/lean/Core.lean` (`ARR-2026-3CCKMJ43D99DATBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean#L91-L98

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem YM246.d4_roots_triangles_and_zero_crossing :
    d4Roots.length = 24 ∧
    d4PosRoots.length = 12 ∧
    allL (fun r => intEq (vec4Dot r r) 2 && intEq (vec4Sum r % 2) 0) d4Roots = true ∧
    originTriangles.length = 96 ∧
    countL triCrossesSiteH0 originTriangles = 0 ∧
    countL triCrossesDiag01 originTriangles = 8 := by sorry
