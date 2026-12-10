-- Prove2me | Theorems.hex_32.hex_17.Thm_BrauerEPRMatching_case1_trace_cs_bound
-- name    : BrauerEPRMatching.case1_trace_cs_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:30.626469+00:00
-- url     : https://prove2.me/theorems/321740e9-8246-5dd2-a347-35652af02765
-- title:
--   Case1 trace cs bound: T07: Unitary trace Cauchy-Schwarz bound for Case 1 (2-term integer core)
-- statement:
--   T07: Unitary trace Cauchy-Schwarz bound for Case 1 (2-term integer core).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.case1_trace_cs_bound` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L85-L92

theorem BrauerEPRMatching.case1_trace_cs_bound (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by sorry
