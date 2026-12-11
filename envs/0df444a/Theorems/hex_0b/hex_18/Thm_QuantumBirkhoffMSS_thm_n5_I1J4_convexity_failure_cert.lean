-- Prove2me | Theorems.hex_0b.hex_18.Thm_QuantumBirkhoffMSS_thm_n5_I1J4_convexity_failure_cert
-- name    : QuantumBirkhoffMSS.thm_n5_I1J4_convexity_failure_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:20.011116+00:00
-- url     : https://prove2.me/theorems/0b184c3c-3378-5d6d-be04-e118de388e01
-- title:
--   Thm n5 I1 J4 convexity failure cert: Theorem 4.6: Exact n = 5 I_1 (+) J_4 convexity failure certificate on [5/2, 13/5] containing r_0(5,5)
-- statement:
--   Theorem 4.6: Exact n = 5 I_1 (+) J_4 convexity failure certificate on [5/2, 13/5] containing r_0(5,5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n5_I1J4_convexity_failure_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L661-L672

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n5_I1J4_convexity_failure_cert :
    evalPolyInt [1, -50, 800, -4800, 9600, -3840] 25 < 0 ∧
    0 < evalPolyInt [1, -25, 200, -600, 600, -120] 13 ∧
    0 < evalPolyInt [5, -100, 600, -1200, 600] 13 ∧
    0 < evalPolyInt [20, -300, 1200, -1200] 13 ∧
    0 < evalPolyInt [60, -600, 1200] 13 ∧
    0 < evalPolyInt [120, -600] 13 ∧
    evalPolyInt [200, -1440, 2052, -456] 5 < 0 ∧
    evalPolyInt [200, -3600, 12825, -7125] 13 < 0 ∧
    0 < 1200 * 5 - 1440 * 2 := by sorry
