-- Prove2me | Theorems.hex_1c.hex_14.Thm_LineSubdivisionCore_q_line_kn_even_mult
-- name    : LineSubdivisionCore.q_line_kn_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:29.053368+00:00
-- url     : https://prove2.me/theorems/1c146126-b8c7-509c-b2b4-e59046c55258
-- title:
--   Q line kn even mult (ARR-2026-1T7DSWQJW68BGRPG)
-- statement:
--   Formalized theorem `LineSubdivisionCore.q_line_kn_even_mult` from **Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signless Laplacian Laws for K_n and K_{d,d}, and Exact k-Subdivision Invariant-Factor Lifting** (`ARR-2026-1T7DSWQJW68BGRPG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L42-L44

theorem LineSubdivisionCore.q_line_kn_even_mult (n m : Nat) (hn : 6 ≤ n) (hm : 2 * n ≤ m) :
    (n - 2) + 2 + (m - 2 * n + 1) + (n - 2) + 1 = m := by sorry
