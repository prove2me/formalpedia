-- Prove2me | Theorems.hex_37.hex_eb.Thm_SeidelTwoGraphSNFCore_paley_cofactor_exp
-- name    : SeidelTwoGraphSNFCore.paley_cofactor_exp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:52:05.021615+00:00
-- url     : https://prove2.me/theorems/37eb6309-77a2-50ad-8171-845ca0c10ed7
-- title:
--   Paley cofactor exp: 16. Theorem 5.1(ii): Paley cofactor exponent: (q - 1)/2 = (q - 3)/2 + 1 for q = 4*k + 1, k >= 1
-- statement:
--   16. Theorem 5.1(ii): Paley cofactor exponent: (q - 1)/2 = (q - 3)/2 + 1 for q = 4*k + 1, k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.paley_cofactor_exp` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L156-L159

theorem SeidelTwoGraphSNFCore.paley_cofactor_exp (k : Nat) (hk : k ≥ 1) :
    (2 * k - 1) + 1 = 2 * k := by sorry
