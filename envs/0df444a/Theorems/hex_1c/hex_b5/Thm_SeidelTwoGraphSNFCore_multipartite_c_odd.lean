-- Prove2me | Theorems.hex_1c.hex_b5.Thm_SeidelTwoGraphSNFCore_multipartite_c_odd
-- name    : SeidelTwoGraphSNFCore.multipartite_c_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:10.447147+00:00
-- url     : https://prove2.me/theorems/1cb5bea7-2718-50b4-bc72-774caabcdb2b
-- title:
--   Multipartite c odd: 7. Theorem 4.1: Complete multipartite Seidel oddness: 2*m - 1 is always odd for m >= 1
-- statement:
--   7. Theorem 4.1: Complete multipartite Seidel oddness: 2*m - 1 is always odd for m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.multipartite_c_odd` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L58-L61

theorem SeidelTwoGraphSNFCore.multipartite_c_odd (m : Nat) (hm : m ≥ 1) :
    (2 * m - 1) % 2 = 1 := by sorry
