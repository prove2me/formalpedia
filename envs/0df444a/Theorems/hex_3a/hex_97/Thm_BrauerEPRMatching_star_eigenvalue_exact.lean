-- Prove2me | Theorems.hex_3a.hex_97.Thm_BrauerEPRMatching_star_eigenvalue_exact
-- name    : BrauerEPRMatching.star_eigenvalue_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:49:51.024461+00:00
-- url     : https://prove2.me/theorems/3a97ccc4-f25d-56d7-b6c3-8b664617b2c5
-- title:
--   Star eigenvalue exact: T12: Exact K_{1,k} star eigenvalue matches K_{a,b} at a = 1, b = k
-- statement:
--   T12: Exact K_{1,k} star eigenvalue matches K_{a,b} at a = 1, b = k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.star_eigenvalue_exact` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L150-L153

theorem BrauerEPRMatching.star_eigenvalue_exact (k d : Int) :
    1 * (d + (k - 1) + (1 - 1)) = k + (d - 1) * 1 := by sorry
