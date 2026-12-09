-- Prove2me | Theorems.hex_2b.hex_53.Thm_SeidelTwoGraphSNFCore_paley_snf_count
-- name    : SeidelTwoGraphSNFCore.paley_snf_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:58.744156+00:00
-- url     : https://prove2.me/theorems/2b532992-c74f-51d4-9a02-157e945fa9dc
-- title:
--   Paley snf count: 15. Theorem 5.1(ii): Paley graph P(q) (q = 4*k + 1, k >= 1) factor count balance:
-- statement:
--   15. Theorem 5.1(ii): Paley graph P(q) (q = 4*k + 1, k >= 1) factor count balance:
--       (2k + 1) + (2k - 1) + 1 = 4k + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.paley_snf_count` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L150-L154

theorem SeidelTwoGraphSNFCore.paley_snf_count (k : Nat) (hk : k ≥ 1) :
    (2 * k + 1) + (2 * k - 1) + 1 = 4 * k + 1 := by sorry
