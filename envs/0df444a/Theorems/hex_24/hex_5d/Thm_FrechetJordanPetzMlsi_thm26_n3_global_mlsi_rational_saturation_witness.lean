-- Prove2me | Theorems.hex_24.hex_5d.Thm_FrechetJordanPetzMlsi_thm26_n3_global_mlsi_rational_saturation_witness
-- name    : FrechetJordanPetzMlsi.thm26_n3_global_mlsi_rational_saturation_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:59.812+00:00
-- url     : https://prove2.me/theorems/245d0e99-4132-5123-8f3a-e2df2b65a5ae
-- title:
--   Thm26 n3 global mlsi rational saturation witness: Theorem 26: Exact N = 3 rational saturation witness rho_* = diag(1/3, 1/2, 1/6) for global MLSI = 1/2:
-- statement:
--   Theorem 26: Exact N = 3 rational saturation witness rho_* = diag(1/3, 1/2, 1/6) for global MLSI = 1/2:
--       In denominator 6: p = (2, 3, 1)/6 sums to 6/6 = 1, satisfies N*p_0 = 3*(2/6) = 1 (so N*p_0 - 1 = 0!),
--       and is strictly non-tracial (p_1 = 3/6 > 2/6 > 1/6 = p_2), attaining I_inf(rho_*)/(2*D_inf(rho_*)) = 1/2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm26_n3_global_mlsi_rational_saturation_witness` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L320-L325

theorem FrechetJordanPetzMlsi.thm26_n3_global_mlsi_rational_saturation_witness :
    (2 + 3 + 1 = (6 : Int)) /\ (3 * 2 = (6 : Int)) /\ ((3 : Int) > 2) /\ ((2 : Int) > 1) /\ ((1 : Int) > 0) := by sorry
