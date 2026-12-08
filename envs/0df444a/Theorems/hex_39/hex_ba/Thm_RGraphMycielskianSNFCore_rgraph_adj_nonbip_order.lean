-- Prove2me | Theorems.hex_39.hex_ba.Thm_RGraphMycielskianSNFCore_rgraph_adj_nonbip_order
-- name    : RGraphMycielskianSNFCore.rgraph_adj_nonbip_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:10.948154+00:00
-- url     : https://prove2.me/theorems/39ba513c-fc66-58ee-bb20-30e0c81b2ffc
-- title:
--   Rgraph adj nonbip order: 10. Non-bipartite R-graph adjacency order identity: 2*(n - 1) + 2 + (m - n) = n + m
-- statement:
--   10. Non-bipartite R-graph adjacency order identity: 2*(n - 1) + 2 + (m - n) = n + m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.rgraph_adj_nonbip_order` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L83-L86

theorem RGraphMycielskianSNFCore.rgraph_adj_nonbip_order (n m : Nat) (hn : 1 <= n) (hm : n <= m) :
    2 * (n - 1) + 2 + (m - n) = n + m := by sorry
