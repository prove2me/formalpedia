-- Prove2me | Theorems.hex_05.hex_0d.Thm_GJoinMultipartiteSNFCore_thm4_type2_family_size3
-- name    : GJoinMultipartiteSNFCore.thm4_type2_family_size3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:26.962406+00:00
-- url     : https://prove2.me/theorems/050dde85-8cd9-5244-98dd-d185788a9fc2
-- title:
--   Thm4 type2 family size3: Theorem 4: Infinitely Many Type-II Egyptian-Fraction Singular Complete Multipartite Graphs
-- statement:
--   Theorem 4: Infinitely Many Type-II Egyptian-Fraction Singular Complete Multipartite Graphs.
--       For s = 0, the singularity condition is q = 1 + sum_{m_u >= 3} m_u / (m_u - 2),
--       cleared of denominators as (q - 1) * P = sum_{u} m_u * (P / (m_u - 2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GJoinMultipartiteSNFCore.thm4_type2_family_size3` from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L81-L87

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm4_type2_family_size3 (t : Nat) :
    let q := 1 + 3 * t
    (q - 1 : Int) - 3 * (t : Int) = 0 := by sorry
