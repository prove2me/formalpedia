-- Prove2me | Theorems.hex_3b.hex_96.Thm_LineSubdivisionCore_l_line_kn_odd_mult
-- name    : LineSubdivisionCore.l_line_kn_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:11.236935+00:00
-- url     : https://prove2.me/theorems/3b96cf77-ec2d-57b9-8b05-3d46b8601544
-- title:
--   L line kn odd mult: 3. L(Line(K_n)) multiplicity conservation for odd n >= 5 and even n >= 6 (m = n*(n-1)/2 >= 2n)
-- statement:
--   3. L(Line(K_n)) multiplicity conservation for odd n >= 5 and even n >= 6 (m = n*(n-1)/2 >= 2n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.l_line_kn_odd_mult` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L28-L31

theorem LineSubdivisionCore.l_line_kn_odd_mult (n m : Nat) (hn : 5 ≤ n) (hm : 2 * n ≤ m) :
    (n - 1) + 1 + (m - 2 * n + 1) + (n - 2) + 1 = m := by sorry
