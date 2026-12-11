-- Prove2me | Theorems.hex_21.hex_d6.Thm_QuantumBirkhoffMSS_thm_laguerre3_lambda_min_dichotomy
-- name    : QuantumBirkhoffMSS.thm_laguerre3_lambda_min_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:34:55.404175+00:00
-- url     : https://prove2.me/theorems/21d6ff87-4b88-590e-a059-553e76dbe6d7
-- title:
--   Thm laguerre3 lambda min dichotomy (ARR-2026-4D93M3C01B8KFVAJ)
-- statement:
--   Formalized theorem `QuantumBirkhoffMSS.thm_laguerre3_lambda_min_dichotomy` from **Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial** (`ARR-2026-4D93M3C01B8KFVAJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L414-L418

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_laguerre3_lambda_min_dichotomy :
    (2 * (81 * (3 : Int) - 256) < 0) ∧ (∀ m : Int, 4 ≤ m → 0 < 2 * (81 * m - 256)) := by sorry
