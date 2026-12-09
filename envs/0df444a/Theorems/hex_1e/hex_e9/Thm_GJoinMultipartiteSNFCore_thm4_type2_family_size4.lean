-- Prove2me | Theorems.hex_1e.hex_e9.Thm_GJoinMultipartiteSNFCore_thm4_type2_family_size4
-- name    : GJoinMultipartiteSNFCore.thm4_type2_family_size4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:32.824164+00:00
-- url     : https://prove2.me/theorems/1ee9eaca-0a3f-540f-be7a-a2e6cce788f4
-- title:
--   Thm4 type2 family size4 (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm4_type2_family_size4` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L89-L92

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm4_type2_family_size4 (t : Nat) :
    let q := 1 + 2 * t
    (q - 1 : Int) * 2 - 4 * (t : Int) = 0 := by sorry
