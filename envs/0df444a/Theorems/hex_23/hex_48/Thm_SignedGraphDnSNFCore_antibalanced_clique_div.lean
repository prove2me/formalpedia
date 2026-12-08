-- Prove2me | Theorems.hex_23.hex_48.Thm_SignedGraphDnSNFCore_antibalanced_clique_div
-- name    : SignedGraphDnSNFCore.antibalanced_clique_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:52:00.303736+00:00
-- url     : https://prove2.me/theorems/23483bc9-38be-5859-90fb-a2139494fccf
-- title:
--   Antibalanced clique div: Anti-balanced complete graph (K_n, -) divisibility chain:
-- statement:
--   Anti-balanced complete graph (K_n, -) divisibility chain:
--       (n - 2) | 2 * (n - 2) * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.antibalanced_clique_div` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L102-L109

theorem SignedGraphDnSNFCore.antibalanced_clique_div (n : Nat) :
    (n - 2) ∣ 2 * (n - 2) * (n - 1) := by sorry
