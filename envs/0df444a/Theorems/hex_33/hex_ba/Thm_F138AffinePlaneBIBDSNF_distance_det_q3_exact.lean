-- Prove2me | Theorems.hex_33.hex_ba.Thm_F138AffinePlaneBIBDSNF_distance_det_q3_exact
-- name    : F138AffinePlaneBIBDSNF.distance_det_q3_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:28:20.751566+00:00
-- url     : https://prove2.me/theorems/33ba5ebc-94a3-5a60-ad8b-550c82feddae
-- title:
--   Distance det q3 exact: 15. Exact q=3 closed-form signed determinant check: -90177536
-- statement:
--   15. Exact q=3 closed-form signed determinant check: -90177536.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_det_q3_exact` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L152-L155

theorem F138AffinePlaneBIBDSNF.distance_det_q3_exact :
    -(3 + 1 : Int) * (5 * 27 - 16 * 9 + 20 * 3 - 8) * (2 ^ 19) * ((3 - 2 : Int) ^ 11)
    = -90177536 := by sorry
