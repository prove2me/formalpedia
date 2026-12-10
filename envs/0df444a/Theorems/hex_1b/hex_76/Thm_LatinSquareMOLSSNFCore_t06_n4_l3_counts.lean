-- Prove2me | Theorems.hex_1b.hex_76.Thm_LatinSquareMOLSSNFCore_t06_n4_l3_counts
-- name    : LatinSquareMOLSSNFCore.t06_n4_l3_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:04.718791+00:00
-- url     : https://prove2.me/theorems/1b76b041-a2c6-5415-b1ff-d4af549b3862
-- title:
--   T06 n4 l3 counts (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t06_n4_l3_counts` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L71-L74

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t06_n4_l3_counts :
    distUnitExp 4 = 6 ∧ distMidExp 4 = 9 ∧ distTopFactor 4 = 21 ∧
    (6 + 1 + 2 + 2 + 4 + 1 : Nat) = 16 ∧
    (6 + 3 + 2 + 4 + 1 : Nat) = 16 := by sorry
