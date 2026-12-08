-- Prove2me | Theorems.hex_07.hex_75.Thm_GraphProductCore_lex_complete_mult
-- name    : GraphProductCore.lex_complete_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:07:56.181633+00:00
-- url     : https://prove2.me/theorems/07750cf9-8791-5de4-be52-6c3f5b27784b
-- title:
--   Lex complete mult: 14. Lexicographic K_n[K_m] = K_{nm} order identity: 1 + (n*m - 2) + 1 = n*m (n*m >= 2)
-- statement:
--   14. Lexicographic K_n[K_m] = K_{nm} order identity: 1 + (n*m - 2) + 1 = n*m (n*m >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.lex_complete_mult` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L112-L115

theorem GraphProductCore.lex_complete_mult (n m : Nat) (h : 2 ≤ n * m) :
    1 + (n * m - 2) + 1 = n * m := by sorry
