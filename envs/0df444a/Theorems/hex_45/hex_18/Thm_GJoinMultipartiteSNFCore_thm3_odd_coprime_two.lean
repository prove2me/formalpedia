-- Prove2me | Theorems.hex_45.hex_18.Thm_GJoinMultipartiteSNFCore_thm3_odd_coprime_two
-- name    : GJoinMultipartiteSNFCore.thm3_odd_coprime_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:17.9336+00:00
-- url     : https://prove2.me/theorems/4518eb5c-c28c-52a6-b4a5-d66be322893e
-- title:
--   Thm3 odd coprime two (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm3_odd_coprime_two` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L62-L79

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm3_odd_coprime_two (m : Int) :
    Int.gcd (2 * m + 1) 2 = 1 := by sorry
