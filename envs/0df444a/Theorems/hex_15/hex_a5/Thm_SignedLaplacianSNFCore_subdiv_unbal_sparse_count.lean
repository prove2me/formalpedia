-- Prove2me | Theorems.hex_15.hex_a5.Thm_SignedLaplacianSNFCore_subdiv_unbal_sparse_count
-- name    : SignedLaplacianSNFCore.subdiv_unbal_sparse_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:52.326912+00:00
-- url     : https://prove2.me/theorems/15a50a83-c7dd-5e81-a90b-e02a376679f5
-- title:
--   Subdiv unbal sparse count: 11. Odd-k unbalanced subdivision factor count (sparse regime n <= m <= 2n)
-- statement:
--   11. Odd-k unbalanced subdivision factor count (sparse regime n <= m <= 2n)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.subdiv_unbal_sparse_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L60-L61

theorem SignedLaplacianSNFCore.subdiv_unbal_sparse_count (n m k : Nat) (hmn : n <= m) (hm2 : m <= 2 * n) :
    (k - 1) * m + (2 * n - m) + (m - n) = n + (k - 1) * m := by sorry
