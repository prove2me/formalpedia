-- Prove2me | Theorems.hex_34.hex_88.Thm_RGraphMycielskianSNFCore_rgraph_adj_bip_order
-- name    : RGraphMycielskianSNFCore.rgraph_adj_bip_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:04.797216+00:00
-- url     : https://prove2.me/theorems/3488d508-cbb2-5f34-ab10-59ba7c8b66e8
-- title:
--   Rgraph adj bip order: 9. Bipartite R-graph adjacency order identity: 2*(n - 1) + 1 + (m + 1 - n) = n + m
-- statement:
--   9. Bipartite R-graph adjacency order identity: 2*(n - 1) + 1 + (m + 1 - n) = n + m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.rgraph_adj_bip_order` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L78-L81

theorem RGraphMycielskianSNFCore.rgraph_adj_bip_order (n m : Nat) (hn : 1 <= n) (hm : n - 1 <= m) :
    2 * (n - 1) + 1 + (m + 1 - n) = n + m := by sorry
