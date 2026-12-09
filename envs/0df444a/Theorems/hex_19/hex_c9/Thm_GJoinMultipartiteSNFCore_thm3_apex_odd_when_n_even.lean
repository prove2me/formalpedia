-- Prove2me | Theorems.hex_19.hex_c9.Thm_GJoinMultipartiteSNFCore_thm3_apex_odd_when_n_even
-- name    : GJoinMultipartiteSNFCore.thm3_apex_odd_when_n_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:03.699852+00:00
-- url     : https://prove2.me/theorems/19c96f35-431e-5747-9879-9b616ccf684a
-- title:
--   Thm3 apex odd when n even (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm3_apex_odd_when_n_even` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L54-L56

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm3_apex_odd_when_n_even (k r : Nat) :
    ((2 * k : Int) - 1 - 2 * (r : Int)) = 2 * ((k : Int) - (r : Int) - 1) + 1 := by sorry
