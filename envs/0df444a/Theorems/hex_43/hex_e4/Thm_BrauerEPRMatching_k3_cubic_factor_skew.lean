-- Prove2me | Theorems.hex_43.hex_e4.Thm_BrauerEPRMatching_k3_cubic_factor_skew
-- name    : BrauerEPRMatching.k3_cubic_factor_skew
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:51:06.965923+00:00
-- url     : https://prove2.me/theorems/43e451ff-d144-5bb8-8e0c-fac054056cb9
-- title:
--   K3 cubic factor skew: T20: Exact factorization of K_3 cubic at c = -1: lam^3 - 3*lam + 2 = (lam + 2)*(lam - 1)^2
-- statement:
--   T20: Exact factorization of K_3 cubic at c = -1: lam^3 - 3*lam + 2 = (lam + 2)*(lam - 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.k3_cubic_factor_skew` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L201-L210

theorem BrauerEPRMatching.k3_cubic_factor_skew (x : Int) :
    x * x * x - 3 * x + 2 = (x + 2) * ((x - 1) * (x - 1)) := by sorry
