-- Prove2me | Theorems.hex_17.hex_9a.Thm_BrauerEPRMatching_star_monogamy_inversion_saturated
-- name    : BrauerEPRMatching.star_monogamy_inversion_saturated
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:53:34.661759+00:00
-- url     : https://prove2.me/theorems/179ab88a-f2ea-5c81-b090-99454654097e
-- title:
--   Star monogamy inversion saturated: T34: For all d >= 3 and k >= d (saturated regime): SO(d) EPR < SU(d) Swap
-- statement:
--   T34: For all d >= 3 and k >= d (saturated regime): SO(d) EPR < SU(d) Swap.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.star_monogamy_inversion_saturated` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L335-L342

theorem BrauerEPRMatching.star_monogamy_inversion_saturated (d k : Int) (hd : 3 ≤ d) (hk : d ≤ k) :
    2 * (k + d - 1) < d * (k + d - 1) := by sorry
