-- Prove2me | Theorems.hex_12.hex_33.Thm_FrechetJordanPetzMlsi_thm20_sld_sharp_radicand_bounds
-- name    : FrechetJordanPetzMlsi.thm20_sld_sharp_radicand_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:42.680278+00:00
-- url     : https://prove2.me/theorems/123329dc-83ef-5494-8ff7-a189be17d06e
-- title:
--   Thm20 sld sharp radicand bounds: Theorem 20: Strict monotonicity & sharp 1/3 upper bound on SLD radicand (1+u)/(3+4u) for u >= 0:
-- statement:
--   Theorem 20: Strict monotonicity & sharp 1/3 upper bound on SLD radicand (1+u)/(3+4u) for u >= 0:
--       1/3 - (1+u)/(3+4u) = u / (3*(3+4u)) >= 0, and (1+u)/(3+4u) - 1/4 = 1 / (4*(3+4u)) > 0,
--       proving 1 - 1/sqrt(3) <= kappa_SLD(Om) < 1/2 strictly for all Om != 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm20_sld_sharp_radicand_bounds` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L218-L224

theorem FrechetJordanPetzMlsi.thm20_sld_sharp_radicand_bounds (u : Int) (hu : u >= 0) :
    ((3 + 4 * u) - 3 * (1 + u) = u) /\ (u >= 0) /\
    (4 * (1 + u) - (3 + 4 * u) = 1) /\ (3 + 4 * u >= 3) := by sorry
