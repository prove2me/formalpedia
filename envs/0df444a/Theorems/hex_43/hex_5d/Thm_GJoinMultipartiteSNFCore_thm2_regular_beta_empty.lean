-- Prove2me | Theorems.hex_43.hex_5d.Thm_GJoinMultipartiteSNFCore_thm2_regular_beta_empty
-- name    : GJoinMultipartiteSNFCore.thm2_regular_beta_empty
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:56:37.734894+00:00
-- url     : https://prove2.me/theorems/435d1222-a1d4-5810-a026-df6346e1aac7
-- title:
--   Thm2 regular beta empty (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm2_regular_beta_empty` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L37-L40

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm2_regular_beta_empty (m : Nat) (hm : 1 <= m) :
    betaReg m 0 = 2 * (m - 1) := by sorry
