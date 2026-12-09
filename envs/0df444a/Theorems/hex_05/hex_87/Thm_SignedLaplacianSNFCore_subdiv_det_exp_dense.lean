-- Prove2me | Theorems.hex_05.hex_87.Thm_SignedLaplacianSNFCore_subdiv_det_exp_dense
-- name    : SignedLaplacianSNFCore.subdiv_det_exp_dense
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:16:10.188564+00:00
-- url     : https://prove2.me/theorems/05875025-001f-5c15-86c4-833d208c230b
-- title:
--   Subdiv det exp dense: 14. Odd-k subdivision determinant exponent conservation: (m - 2n) + n = m - n
-- statement:
--   14. Odd-k subdivision determinant exponent conservation: (m - 2n) + n = m - n
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.subdiv_det_exp_dense` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L76-L77

theorem SignedLaplacianSNFCore.subdiv_det_exp_dense (n m : Nat) (h2n : 2 * n <= m) :
    (m - 2 * n) + n = m - n := by sorry
