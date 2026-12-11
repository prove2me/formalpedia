-- Prove2me | Theorems.hex_2f.hex_cc.Thm_QuantumBirkhoffMSS_thm_n7_xconv_eq_3_gt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n7_xconv_eq_3_gt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:13.993017+00:00
-- url     : https://prove2.me/theorems/2fccc1fb-259e-5c9e-95da-bf2bb055f922
-- title:
--   Thm n7 xconv eq 3 gt r0 cert: Theorem 4.5: Exact Z certificate that x_conv(I_7) = 3 > r_0(7,7)
-- statement:
--   Theorem 4.5: Exact Z certificate that x_conv(I_7) = 3 > r_0(7,7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n7_xconv_eq_3_gt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L649-L659

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n7_xconv_eq_3_gt_r0_cert :
    (7 * 3 * 3 - 4 * (7 - 2) * 3 - (7 - 4) = 0) ∧
    0 < evalPolyInt [1, -49, 882, -7350, 29400, -52920, 35280, -5040] 21 ∧
    0 < evalPolyInt [7, -294, 4410, -29400, 88200, -105840, 35280] 21 ∧
    0 < evalPolyInt [42, -1470, 17640, -88200, 176400, -105840] 21 ∧
    0 < evalPolyInt [210, -5880, 52920, -176400, 176400] 21 ∧
    0 < evalPolyInt [840, -17640, 105840, -176400] 21 ∧
    0 < evalPolyInt [2520, -35280, 105840] 21 ∧
    0 < evalPolyInt [5040, -35280] 21 := by sorry
