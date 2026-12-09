-- Prove2me | Theorems.hex_1a.hex_8c.Thm_GJoinMultipartiteSNFCore_thm2_regular_beta_cycle
-- name    : GJoinMultipartiteSNFCore.thm2_regular_beta_cycle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:56:46.515906+00:00
-- url     : https://prove2.me/theorems/1a8c178f-ce67-50ee-9521-28b170c4a83e
-- title:
--   Thm2 regular beta cycle (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm2_regular_beta_cycle` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L42-L45

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm2_regular_beta_cycle (m : Nat) (hm : 3 <= m) :
    betaReg m 2 = 2 * (m - 2) := by sorry
