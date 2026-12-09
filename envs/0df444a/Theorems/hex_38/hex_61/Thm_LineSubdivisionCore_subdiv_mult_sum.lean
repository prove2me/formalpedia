-- Prove2me | Theorems.hex_38.hex_61.Thm_LineSubdivisionCore_subdiv_mult_sum
-- name    : LineSubdivisionCore.subdiv_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:44:57.558929+00:00
-- url     : https://prove2.me/theorems/386190ea-b3f6-5e5f-889f-4c63779ce8bd
-- title:
--   Subdiv mult sum: 10. Universal k-subdivision S_k(G) vertex-count conservation (k >= 2, m >= n - 1 >= 1, r <= beta)
-- statement:
--   10. Universal k-subdivision S_k(G) vertex-count conservation (k >= 2, m >= n - 1 >= 1, r <= beta).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.subdiv_mult_sum` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L146-L156

theorem LineSubdivisionCore.subdiv_mult_sum (n m k r : Nat) (hn : 1 ≤ n) (hconn : n - 1 ≤ m) (hk : 2 ≤ k)
    (hr : r ≤ m - (n - 1)) :
    ((k - 2) * m + 2 * (n - 1)) + ((m - (n - 1)) - r) + r + 1 = n + (k - 1) * m := by sorry
