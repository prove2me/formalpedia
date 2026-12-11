-- Prove2me | Theorems.hex_08.hex_27.Thm_WeightedHermitianSquareEnergy_star_clique_minst_exact_algebra
-- name    : WeightedHermitianSquareEnergy.star_clique_minst_exact_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:38.699338+00:00
-- url     : https://prove2.me/theorems/08277bf3-b340-58fb-969b-b12d2ad572fd
-- title:
--   Star clique minst exact algebra: Exact Star-in-K_n MinST inequality core (Theorem 1.4(c)):
-- statement:
--   Exact Star-in-K_n MinST inequality core (Theorem 1.4(c)):
--       for `n >= 3` (writing `m = n - 2 >= 1`) and `0 <= b <= a` (cleared integers),
--         `(m * b + 2 * a)^2 <= m^2 * b^2 + 4 * (m + 1) * a^2`,
--       which is equivalent to `4 * m * a * (a - b) >= 0` (exact equality at `b = a`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.star_clique_minst_exact_algebra` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L200-L240

theorem WeightedHermitianSquareEnergy.star_clique_minst_exact_algebra (m a b : Int)
    (hm : 0 <= m) (ha : 0 <= a) (hba : b <= a) :
    (m * b + 2 * a) * (m * b + 2 * a) <= m * m * (b * b) + 4 * (m + 1) * (a * a) := by sorry
