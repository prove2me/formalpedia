-- Prove2me | Theorems.hex_45.hex_b8.Thm_BrauerEPRMatching_column_sum_decomposition
-- name    : BrauerEPRMatching.column_sum_decomposition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:48:11.408722+00:00
-- url     : https://prove2.me/theorems/45b86dd4-969e-5cf1-97a7-6660fc20a511
-- title:
--   Column sum decomposition: T01: Exact column-sum identity for diagonal block B_k(G, w)
-- statement:
--   T01: Exact column-sum identity for diagonal block B_k(G, w).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.column_sum_decomposition` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L39-L43

theorem BrauerEPRMatching.column_sum_decomposition (d w_M w_F : Int) :
    d * w_M + (w_F - w_M) = w_F + (d - 1) * w_M := by sorry
