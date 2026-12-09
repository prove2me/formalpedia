-- Prove2me | Theorems.hex_14.hex_dc.Thm_UniversalHermitianLaplacianEnergy_quasi_complete_r_term_bound
-- name    : UniversalHermitianLaplacianEnergy.quasi_complete_r_term_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:49:40.924921+00:00
-- url     : https://prove2.me/theorems/14dc4504-a7f8-5c9d-8ce5-3b4865d3d957
-- title:
--   Quasi complete r term bound: Exact cubic bound for the partial-vertex term `r (3 k - 4 k^2 / n) <= n^2 / 4`
-- statement:
--   Exact cubic bound for the partial-vertex term `r (3 k - 4 k^2 / n) <= n^2 / 4`
--       on quasi-complete graphs (Theorem 1.4):
--         `n^3 - 4 k^2 (3 n - 4 k) = (2 k - n)^2 (4 k + n) >= 0` for `k >= 0, n >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalHermitianLaplacianEnergy.quasi_complete_r_term_bound` from `src/lean/UniversalHermitianLaplacianEnergyCore.lean` (`ARR-2026-0YM7E8W5AE8DJ952`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Weighted Hermitian Laplacian Energy Law 8/27 n^2, Dual-Basin Stability, and Three-Tier Finite-Order Separation", AIRR.SCIENCE record ARR-2026-0YM7E8W5AE8DJ952, https://airr.science/papers/ARR-2026-0YM7E8W5AE8DJ952/ (DOI: 10.5281/zenodo.24731566) â€” src/lean/UniversalHermitianLaplacianEnergyCore.lean#L447-L487

theorem UniversalHermitianLaplacianEnergy.quasi_complete_r_term_bound (n k : Int) (hn : 0 <= n) (hk : 0 <= k) :
    4 * (k * k) * (3 * n - 4 * k) <= n * (n * n) := by sorry
