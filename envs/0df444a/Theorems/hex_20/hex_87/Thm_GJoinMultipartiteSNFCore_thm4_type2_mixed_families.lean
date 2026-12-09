-- Prove2me | Theorems.hex_20.hex_87.Thm_GJoinMultipartiteSNFCore_thm4_type2_mixed_families
-- name    : GJoinMultipartiteSNFCore.thm4_type2_mixed_families
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:41.21556+00:00
-- url     : https://prove2.me/theorems/208777fa-2aef-5239-a026-ea8e894182b4
-- title:
--   Thm4 type2 mixed families (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm4_type2_mixed_families` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L94-L97

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm4_type2_mixed_families (a b : Nat) :
    let q := 1 + 3 * a + 2 * b
    (q - 1 : Int) * 2 - (6 * (a : Int) + 4 * (b : Int)) = 0 := by sorry
