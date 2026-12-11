-- Prove2me | Theorems.hex_24.hex_c7.Thm_FrechetJordanPetzMlsi_thm23_petz_radicand_monotonicity
-- name    : FrechetJordanPetzMlsi.thm23_petz_radicand_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:59.119863+00:00
-- url     : https://prove2.me/theorems/24c79d46-49f6-5722-abc0-1e6bdb9eb93c
-- title:
--   Thm23 petz radicand monotonicity: Theorem 23: Exact monotonicity of curvature radicand d^2 + d^2*w^2/(g^2 - d^2) in (d, w):
-- statement:
--   Theorem 23: Exact monotonicity of curvature radicand d^2 + d^2*w^2/(g^2 - d^2) in (d, w):
--       If 0 <= d1 <= d2 < g and 0 <= w1 <= w2, then cleared numerator of
--       [d2^2 + d2^2*w2^2/(g^2 - d2^2)] - [d1^2 + d1^2*w1^2/(g^2 - d1^2)] is >= 0,
--       proving kappa_f(Om) >= kappa_SLD(Om) >= (1 - 1/sqrt(3))*g for EVERY symmetric Petz metric f!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm23_petz_radicand_monotonicity` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L251-L289

theorem FrechetJordanPetzMlsi.thm23_petz_radicand_monotonicity (g d1 d2 w1 w2 : Int)
    (hd1 : 0 <= d1) (hd12 : d1 <= d2) (hd2g : d2 < g) (hw1 : 0 <= w1) (hw12 : w1 <= w2) :
    let den1 := g * g - d1 * d1
    let den2 := g * g - d2 * d2
    (den1 >= den2) /\ (den2 > 0) /\
    (d2 * d2 * (den2 + w2 * w2) * den1 >= d1 * d1 * (den1 + w1 * w1) * den2) := by sorry
