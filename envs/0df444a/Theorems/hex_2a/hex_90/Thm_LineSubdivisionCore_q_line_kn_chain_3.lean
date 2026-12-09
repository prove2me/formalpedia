-- Prove2me | Theorems.hex_2a.hex_90.Thm_LineSubdivisionCore_q_line_kn_chain_3
-- name    : LineSubdivisionCore.q_line_kn_chain_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:44:10.272548+00:00
-- url     : https://prove2.me/theorems/2a905e53-e3f7-529d-af29-13d7ca0788e7
-- title:
--   Q line kn chain 3 (ARR-2026-1T7DSWQJW68BGRPG)
-- statement:
--   Formalized theorem `LineSubdivisionCore.q_line_kn_chain_3` from **Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signless Laplacian Laws for K_n and K_{d,d}, and Exact k-Subdivision Invariant-Factor Lifting** (`ARR-2026-1T7DSWQJW68BGRPG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L79-L81

theorem LineSubdivisionCore.q_line_kn_chain_3 (n : Nat) :
    ((2 * n - 6) * (3 * n - 8)) ∣ ((n - 2) * ((2 * n - 6) * (3 * n - 8))) := by sorry
