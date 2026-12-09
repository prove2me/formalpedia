-- Prove2me | Theorems.hex_02.hex_5e.Thm_GromovDistanceSNFCore_bip_cactus_order_sum
-- name    : GromovDistanceSNFCore.bip_cactus_order_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:04:29.804589+00:00
-- url     : https://prove2.me/theorems/025ec9ef-72bb-5df7-82d4-0def54f429b6
-- title:
--   Bip cactus order sum: 15. Bipartite (even-cycle & bridge) cactus order conservation:
-- statement:
--   15. Bipartite (even-cycle & bridge) cactus order conservation:
--       for b blocks of sizes 2*k_i with K = sum k_i >= 2 and N = 1 + sum(2*k_i - 1) = 1 + 2*K - b,
--       nonzero count (1 + K) + nullity (K - b) = 1 + 2*K - b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.bip_cactus_order_sum` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L120-L125

theorem GromovDistanceSNFCore.bip_cactus_order_sum (K b : Nat) (hK : 2 <= K) (hb : b <= K) :
    (2 + (K - 2) + 1) + (K - b) = 1 + 2 * K - b := by sorry
