-- Prove2me | Theorems.hex_43.hex_63.Thm_SignedGraphDnSNFCore_dn_edge_down_even_mult
-- name    : SignedGraphDnSNFCore.dn_edge_down_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:50:48.295387+00:00
-- url     : https://prove2.me/theorems/43631bdd-2421-51c4-ae40-59ae79041653
-- title:
--   Dn edge down even mult: Exact multiplicity balance for D_n-Cartan edge-down Laplacian B^T B on even n >= 4:
-- statement:
--   Exact multiplicity balance for D_n-Cartan edge-down Laplacian B^T B on even n >= 4:
--       (n - 2) + 2 + (m - n) = m for m >= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.dn_edge_down_even_mult` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L29-L33

theorem SignedGraphDnSNFCore.dn_edge_down_even_mult (n m : Nat) (hn : 4 <= n) (hm : n <= m) :
    (n - 2) + 2 + (m - n) = m := by sorry
