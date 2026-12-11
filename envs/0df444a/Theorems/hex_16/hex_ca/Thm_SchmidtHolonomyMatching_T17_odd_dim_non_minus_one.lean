-- Prove2me | Theorems.hex_16.hex_ca.Thm_SchmidtHolonomyMatching_T17_odd_dim_non_minus_one
-- name    : SchmidtHolonomyMatching.T17_odd_dim_non_minus_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:31:22.128508+00:00
-- url     : https://prove2.me/theorems/16ca8386-e336-5f6d-87b4-e1e92a242e8b
-- title:
--   T17 odd dim non minus one: T17: Odd dimension parity: an even number 2m <= 2k+1 must be strictly < 2k+1
-- statement:
--   T17: Odd dimension parity: an even number 2m <= 2k+1 must be strictly < 2k+1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T17_odd_dim_non_minus_one` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L191-L194

theorem SchmidtHolonomyMatching.T17_odd_dim_non_minus_one (k m : Int) (hm : 2 * m ≤ 2 * k + 1) :
    2 * m < 2 * k + 1 := by sorry
