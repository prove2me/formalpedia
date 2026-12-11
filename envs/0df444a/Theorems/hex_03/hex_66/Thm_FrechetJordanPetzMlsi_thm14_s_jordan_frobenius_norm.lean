-- Prove2me | Theorems.hex_03.hex_66.Thm_FrechetJordanPetzMlsi_thm14_s_jordan_frobenius_norm
-- name    : FrechetJordanPetzMlsi.thm14_s_jordan_frobenius_norm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:12.49236+00:00
-- url     : https://prove2.me/theorems/0366b6e0-195e-59bc-afe6-7a6ba0e845cc
-- title:
--   Thm14 s jordan frobenius norm: Theorem 14: Exact squared Frobenius norm Tr(S_Jordan^2) / Var(H) for all N >= 3:
-- statement:
--   Theorem 14: Exact squared Frobenius norm Tr(S_Jordan^2) / Var(H) for all N >= 3:
--       2 * [(N-2)/4] + 4*(N-2) * [N^2 / (8*(N+2))] = (N - 2)*(N^2 + N + 2) / (2*(N + 2)).
--       Cleared by 2*(N + 2): (N - 2)*(N + 2) + (N - 2)*N^2 = (N - 2)*(N^2 + N + 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm14_s_jordan_frobenius_norm` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L166-L171

theorem FrechetJordanPetzMlsi.thm14_s_jordan_frobenius_norm (N : Int) :
    (N - 2) * (N + 2) + (N - 2) * N * N = (N - 2) * (N * N + N + 2) := by sorry
