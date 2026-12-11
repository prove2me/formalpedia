-- Prove2me | Theorems.hex_13.hex_9a.Thm_FrechetJordanPetzMlsi_thm32_saturation_manifold_dimension
-- name    : FrechetJordanPetzMlsi.thm32_saturation_manifold_dimension
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:35.568405+00:00
-- url     : https://prove2.me/theorems/139a8fa8-a450-56a5-9cb9-fca6b62c21a5
-- title:
--   Thm32 saturation manifold dimension: Theorem 32: Exact dimension of the global MLSI saturation manifold for all N >= 3:
-- statement:
--   Theorem 32: Exact dimension of the global MLSI saturation manifold for all N >= 3:
--       Fixing |psi> as an eigenvector with eigenvalue 1/N leaves the full (N-1)-dimensional state space
--       S_+(C^{N-1}) of real dimension (N-1)^2 - 1 = N^2 - 2N >= 3 (and for mixed traceless perturbations
--       spanning V_{perp,0}, all modes simultaneously saturate I_inf / (2 D_inf) = 1/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm32_saturation_manifold_dimension` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L364-L375

theorem FrechetJordanPetzMlsi.thm32_saturation_manifold_dimension (N : Int) (hN : N >= 3) :
    (N - 1) * (N - 1) - 1 = N * N - 2 * N /\
    N * N - 2 * N >= 3 /\
    (N * N - 1) - (N * N - 2 * N) = 2 * N - 1 := by sorry
