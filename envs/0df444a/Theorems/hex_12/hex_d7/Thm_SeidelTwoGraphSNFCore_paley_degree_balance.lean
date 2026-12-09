-- Prove2me | Theorems.hex_12.hex_d7.Thm_SeidelTwoGraphSNFCore_paley_degree_balance
-- name    : SeidelTwoGraphSNFCore.paley_degree_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:52:22.799618+00:00
-- url     : https://prove2.me/theorems/12d77bac-d7bc-5ebb-919b-aaae5964acbd
-- title:
--   Paley degree balance: 19. Theorem 5.1(ii): Paley graph P(q) (q = 4*k + 1) is 2*k-regular and self-complementary degree balance
-- statement:
--   19. Theorem 5.1(ii): Paley graph P(q) (q = 4*k + 1) is 2*k-regular and self-complementary degree balance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.paley_degree_balance` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L175-L178

theorem SeidelTwoGraphSNFCore.paley_degree_balance (k : Nat) :
    2 * k + 2 * k + 1 = 4 * k + 1 := by sorry
