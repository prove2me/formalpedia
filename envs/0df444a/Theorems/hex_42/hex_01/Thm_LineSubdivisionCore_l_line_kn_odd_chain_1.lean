-- Prove2me | Theorems.hex_42.hex_01.Thm_LineSubdivisionCore_l_line_kn_odd_chain_1
-- name    : LineSubdivisionCore.l_line_kn_odd_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:34.533525+00:00
-- url     : https://prove2.me/theorems/4201aa7f-f700-5113-aae9-c0549cc70961
-- title:
--   L line kn odd chain 1: 5. L(Line(K_n)) divisibility chains:
-- statement:
--   5. L(Line(K_n)) divisibility chains:
--       odd n=2k+1: 4 | 2*(n-1) | 2*n*(n-1); even n=2k: 2 | 2*(n-1) | 2*n*(n-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.l_line_kn_odd_chain_1` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L46-L51

theorem LineSubdivisionCore.l_line_kn_odd_chain_1 (k : Nat) :
    4 ∣ (2 * (2 * k)) := by sorry
