-- Prove2me | Theorems.hex_05.hex_29.Thm_SeidelTwoGraphSNFCore_mod4_1_quadratic_form
-- name    : SeidelTwoGraphSNFCore.mod4_1_quadratic_form
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:50:46.408286+00:00
-- url     : https://prove2.me/theorems/0529601d-411a-511e-8180-10554a22dcf8
-- title:
--   Mod4 1 quadratic form: 3. Theorem 2.1: Order n = 4*k + 1 implies 4 divides n * (n - 1)
-- statement:
--   3. Theorem 2.1: Order n = 4*k + 1 implies 4 divides n * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.mod4_1_quadratic_form` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L32-L37

theorem SeidelTwoGraphSNFCore.mod4_1_quadratic_form (k : Nat) :
    ((4 * k + 1) * (4 * k)) % 4 = 0 := by sorry
