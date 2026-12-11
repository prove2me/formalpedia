-- Prove2me | Theorems.hex_17.hex_45.Thm_SchmidtHolonomyMatching_T30_dc5_exact_sign_flip
-- name    : SchmidtHolonomyMatching.T30_dc5_exact_sign_flip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:32:28.082465+00:00
-- url     : https://prove2.me/theorems/1745deba-1530-59e5-a5e2-29f3da5ed01f
-- title:
--   T30 dc5 exact sign flip: T30: Exact phase-transition sign flip at d = 2, 3, 4 vs d = 5
-- statement:
--   T30: Exact phase-transition sign flip at d = 2, 3, 4 vs d = 5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T30_dc5_exact_sign_flip` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L295-L301

theorem SchmidtHolonomyMatching.T30_dc5_exact_sign_flip :
    (2 * 2 * 2 - 7 * (2 * 2) + 11 * 2 - 4 : Int) = -2 ∧
    (3 * 3 * 3 - 7 * (3 * 3) + 11 * 3 - 4 : Int) = -7 ∧
    (4 * 4 * 4 - 7 * (4 * 4) + 11 * 4 - 4 : Int) = -8 ∧
    (5 * 5 * 5 - 7 * (5 * 5) + 11 * 5 - 4 : Int) = 1 := by sorry
