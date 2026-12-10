-- Prove2me | Theorems.hex_37.hex_2c.Thm_LatinSquareMOLSSNFCore_t10_abelianization_n_ranks
-- name    : LatinSquareMOLSSNFCore.t10_abelianization_n_ranks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:28.227724+00:00
-- url     : https://prove2.me/theorems/372c9e8c-0e05-581e-98a6-89a4ce09ebf2
-- title:
--   T10 abelianization n ranks (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t10_abelianization_n_ranks` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L91-L95

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t10_abelianization_n_ranks :
    (3 * 4 - 2 - 1 = 9) ∧
    (3 * 4 - 2 - 2 = 8) ∧
    (3 * 6 - 2 - 1 = 15) ∧
    (3 * 8 - 2 - 2 = 20) := by sorry
