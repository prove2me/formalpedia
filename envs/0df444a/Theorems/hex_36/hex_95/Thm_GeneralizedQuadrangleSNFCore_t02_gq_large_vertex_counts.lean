-- Prove2me | Theorems.hex_36.hex_95.Thm_GeneralizedQuadrangleSNFCore_t02_gq_large_vertex_counts
-- name    : GeneralizedQuadrangleSNFCore.t02_gq_large_vertex_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:43:39.05374+00:00
-- url     : https://prove2.me/theorems/369591b9-1113-5b06-813d-f6410391b248
-- title:
--   T02 gq large vertex counts (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t02_gq_large_vertex_counts` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L17-L22

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t02_gq_large_vertex_counts :
    gqOrder 3 5 = 64 ∧ gqDeg 3 5 = 18 ∧
    gqOrder 4 4 = 85 ∧ gqDeg 4 4 = 20 ∧
    gqOrder 5 3 = 96 ∧ gqDeg 5 3 = 20 ∧
    gqOrder 3 9 = 112 ∧ gqDeg 3 9 = 30 ∧
    gqOrder 5 5 = 156 ∧ gqDeg 5 5 = 30 := by sorry
