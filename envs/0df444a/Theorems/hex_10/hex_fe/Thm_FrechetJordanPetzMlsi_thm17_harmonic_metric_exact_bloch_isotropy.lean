-- Prove2me | Theorems.hex_10.hex_fe.Thm_FrechetJordanPetzMlsi_thm17_harmonic_metric_exact_bloch_isotropy
-- name    : FrechetJordanPetzMlsi.thm17_harmonic_metric_exact_bloch_isotropy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:24.401084+00:00
-- url     : https://prove2.me/theorems/10fe6db8-10f1-5eb2-9a25-e64158b989b7
-- title:
--   Thm17 harmonic metric exact bloch isotropy: Theorem 17: Exact harmonic-metric Bloch isotropy in N = 2 for all r in [0, 1):
-- statement:
--   Theorem 17: Exact harmonic-metric Bloch isotropy in N = 2 for all r in [0, 1):
--       With p = (1+r)/2, q = (1-r)/2 (cleared by 2*D: p = D+R, q = D-R),
--       harmonic mean 2*p*q/(p+q) = (D^2 - R^2)/(2*D) = M_par^{-1}, so rho_{m,HARM}^2 = 1 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm17_harmonic_metric_exact_bloch_isotropy` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L194-L199

theorem FrechetJordanPetzMlsi.thm17_harmonic_metric_exact_bloch_isotropy (D R : Int) :
    2 * (D + R) * (D - R) * D = (D + R + (D - R)) * (D * D - R * R) := by sorry
