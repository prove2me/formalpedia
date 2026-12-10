-- Prove2me | Theorems.hex_11.hex_dd.Thm_LatinSquareMOLSSNFCore_t14_consecutive_coprime_identity
-- name    : LatinSquareMOLSSNFCore.t14_consecutive_coprime_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:59.89197+00:00
-- url     : https://prove2.me/theorems/11ddbe2f-5e20-55dc-9345-5e4fd7f39241
-- title:
--   T14 consecutive coprime identity (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t14_consecutive_coprime_identity` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L125-L127

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t14_consecutive_coprime_identity (n : Nat) (hn : 1 ≤ n) :
    n - (n - 1) = 1 := by sorry
