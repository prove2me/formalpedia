-- Prove2me | Theorems.hex_44.hex_01.Thm_F129LineJoinMultipartiteCore_gcd_lcm_product
-- name    : F129LineJoinMultipartiteCore.gcd_lcm_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:37.011699+00:00
-- url     : https://prove2.me/theorems/4401b96b-7398-5bea-a213-cb8473f88115
-- title:
--   Gcd lcm product: 9. Exact 2-tuple coprime SNF conservation (gcd * lcm = a * b)
-- statement:
--   9. Exact 2-tuple coprime SNF conservation (gcd * lcm = a * b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.gcd_lcm_product` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L57-L58

theorem F129LineJoinMultipartiteCore.gcd_lcm_product (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b := by sorry
