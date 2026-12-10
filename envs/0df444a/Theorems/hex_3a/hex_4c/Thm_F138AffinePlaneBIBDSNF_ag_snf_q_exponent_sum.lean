-- Prove2me | Theorems.hex_3a.hex_4c.Thm_F138AffinePlaneBIBDSNF_ag_snf_q_exponent_sum
-- name    : F138AffinePlaneBIBDSNF.ag_snf_q_exponent_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:20.291111+00:00
-- url     : https://prove2.me/theorems/3a4cb18a-e9d8-5096-8318-afca20cafb70
-- title:
--   Ag snf q exponent sum: 5. Dual Gram matrix log_q determinant exponent: 1 + 2*(q^2 - q - 2) + 3*q = 2*q^2 + q - 3
-- statement:
--   5. Dual Gram matrix log_q determinant exponent: 1 + 2*(q^2 - q - 2) + 3*q = 2*q^2 + q - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.ag_snf_q_exponent_sum` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L36-L39

theorem F138AffinePlaneBIBDSNF.ag_snf_q_exponent_sum (q : Int) :
    1 + 2 * (q * q - q - 2) + 3 * q = 2 * (q * q) + q - 3 := by sorry
