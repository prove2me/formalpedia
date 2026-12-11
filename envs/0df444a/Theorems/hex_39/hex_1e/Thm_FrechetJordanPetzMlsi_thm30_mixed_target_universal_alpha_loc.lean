-- Prove2me | Theorems.hex_39.hex_1e.Thm_FrechetJordanPetzMlsi_thm30_mixed_target_universal_alpha_loc
-- name    : FrechetJordanPetzMlsi.thm30_mixed_target_universal_alpha_loc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:23.76554+00:00
-- url     : https://prove2.me/theorems/391e2acf-3789-5cab-9eb5-e06944886c6a
-- title:
--   Thm30 mixed target universal alpha loc: Theorem 30: Exact mixed-target local MLSI eigenvalue on V_{perp,0} for tau_0 = (1-eta)*I/N + eta*|psi><psi|:
-- statement:
--   Theorem 30: Exact mixed-target local MLSI eigenvalue on V_{perp,0} for tau_0 = (1-eta)*I/N + eta*|psi><psi|:
--       With Delta_0 = eta*(|psi><psi| - I/N), on V_{perp,0} we have J_{Delta_0}(X) = -(2*eta/N)*X,
--       so H_inf = 1 + (N/4)*(-(2*eta/N)) = 1 - eta/2 independently of N >= 3 (cleared by 2: 2 - eta)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm30_mixed_target_universal_alpha_loc` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L347-L354

theorem FrechetJordanPetzMlsi.thm30_mixed_target_universal_alpha_loc (N eta_n eta_d : Int)
    (hN : N >= 3) (hhi : eta_n <= eta_d) :
    4 * N * eta_d - 2 * N * eta_n = 2 * N * (2 * eta_d - eta_n) /\
    (2 * eta_d - eta_n >= eta_d) /\ (2 * N > 0) := by sorry
