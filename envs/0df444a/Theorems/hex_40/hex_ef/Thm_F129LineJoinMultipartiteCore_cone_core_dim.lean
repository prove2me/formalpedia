-- Prove2me | Theorems.hex_40.hex_ef.Thm_F129LineJoinMultipartiteCore_cone_core_dim
-- name    : F129LineJoinMultipartiteCore.cone_core_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:13.241737+00:00
-- url     : https://prove2.me/theorems/40ef992f-1ecc-58c1-a7a1-22a01ccfa0a7
-- title:
--   Cone core dim: 6. r-Cone ambient order matches true-twin shelf + (n+2) core: (r - 2) + (n + 2) = n + r
-- statement:
--   6. r-Cone ambient order matches true-twin shelf + (n+2) core: (r - 2) + (n + 2) = n + r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.cone_core_dim` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L44-L45

theorem F129LineJoinMultipartiteCore.cone_core_dim (n r : Nat) (hr : 2 <= r) :
    (r - 2) + (n + 2) = n + r := by sorry
