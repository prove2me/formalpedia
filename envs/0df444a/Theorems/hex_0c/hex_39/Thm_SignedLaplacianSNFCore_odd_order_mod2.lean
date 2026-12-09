-- Prove2me | Theorems.hex_0c.hex_39.Thm_SignedLaplacianSNFCore_odd_order_mod2
-- name    : SignedLaplacianSNFCore.odd_order_mod2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:16.547742+00:00
-- url     : https://prove2.me/theorems/0c398d5b-aee3-52ac-9abb-28e8aee021a1
-- title:
--   Odd order mod2: 5. Odd n parity gives (1^{n-1}, 4) branch: 2k + 1 is odd
-- statement:
--   5. Odd n parity gives (1^{n-1}, 4) branch: 2k + 1 is odd
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.odd_order_mod2` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L32-L32

theorem SignedLaplacianSNFCore.odd_order_mod2 (k : Nat) : (2 * k + 1) % 2 = 1 := by sorry
