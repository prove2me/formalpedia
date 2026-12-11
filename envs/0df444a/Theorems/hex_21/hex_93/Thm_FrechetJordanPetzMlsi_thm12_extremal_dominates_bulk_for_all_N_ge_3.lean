-- Prove2me | Theorems.hex_21.hex_93.Thm_FrechetJordanPetzMlsi_thm12_extremal_dominates_bulk_for_all_N_ge_3
-- name    : FrechetJordanPetzMlsi.thm12_extremal_dominates_bulk_for_all_N_ge_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:00.950023+00:00
-- url     : https://prove2.me/theorems/2193b1ab-ff29-5144-962e-13178b1f285b
-- title:
--   Thm12 extremal dominates bulk for all N ge 3: Theorem 12: Strict dominance of the extremal tridiagonal eigenvalue over the bulk eigenvalue:
-- statement:
--   Theorem 12: Strict dominance of the extremal tridiagonal eigenvalue over the bulk eigenvalue:
--       For every N >= 3, (N - 2)/4 > N^2 / (8*(N + 2)), because cleared difference equals
--       2*(N - 2)*(N + 2) - N^2 = N^2 - 8 >= 1 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm12_extremal_dominates_bulk_for_all_N_ge_3` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L147-L153

theorem FrechetJordanPetzMlsi.thm12_extremal_dominates_bulk_for_all_N_ge_3 (N : Int) (hN : N >= 3) :
    2 * (N - 2) * (N + 2) - N * N = N * N - 8 /\ N * N - 8 >= 1 := by sorry
