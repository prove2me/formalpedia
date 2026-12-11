-- Prove2me | Theorems.hex_31.hex_09.Thm_SchmidtHolonomyMatching_T36_aligned_ratio_range
-- name    : SchmidtHolonomyMatching.T36_aligned_ratio_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:32:56.762148+00:00
-- url     : https://prove2.me/theorems/3109db3f-2940-550d-a837-564b8726d592
-- title:
--   T36 aligned ratio range: T36: Strict beyond-half monotonicity of 1/(2 - kappa) in kappa in [1/d, 1]
-- statement:
--   T36: Strict beyond-half monotonicity of 1/(2 - kappa) in kappa in [1/d, 1].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T36_aligned_ratio_range` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L401-L411

theorem SchmidtHolonomyMatching.T36_aligned_ratio_range (p q d : Int)
    (_hd : 2 ≤ d) (_hq : 0 < q) (hlo : q ≤ d * p) (hhi : p ≤ q) :
    d * (2 * q - p) ≤ (2 * d - 1) * q ∧ (2 * q - p) ≥ q := by sorry
