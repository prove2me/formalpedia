-- Prove2me | Theorems.hex_38.hex_bb.Thm_BrauerEPRMatching_golden_ratio_d2_upper_r
-- name    : BrauerEPRMatching.golden_ratio_d2_upper_r
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:53:00.4345+00:00
-- url     : https://prove2.me/theorems/38bb268d-634d-5f1f-a07f-34c2e4b994a6
-- title:
--   Golden ratio d2 upper r: T29: Exact d = 2 upper-r regime (r >= 1/2): pure EPR matching gives (1 + 3r)/(2(1+r)) >= 5/6
-- statement:
--   T29: Exact d = 2 upper-r regime (r >= 1/2): pure EPR matching gives (1 + 3r)/(2(1+r)) >= 5/6.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.golden_ratio_d2_upper_r` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L299-L302

theorem BrauerEPRMatching.golden_ratio_d2_upper_r (r_num r_den : Int) (hr : r_den ≤ 2 * r_num) :
    5 * (2 * (r_den + r_num)) ≤ 6 * (r_den + 3 * r_num) := by sorry
