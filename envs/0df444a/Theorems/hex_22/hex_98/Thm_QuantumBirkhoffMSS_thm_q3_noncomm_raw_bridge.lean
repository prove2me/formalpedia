-- Prove2me | Theorems.hex_22.hex_98.Thm_QuantumBirkhoffMSS_thm_q3_noncomm_raw_bridge
-- name    : QuantumBirkhoffMSS.thm_q3_noncomm_raw_bridge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:34:14.229566+00:00
-- url     : https://prove2.me/theorems/2298582a-3f2e-52ca-a35f-fdbcc1c281e4
-- title:
--   Thm q3 noncomm raw bridge (ARR-2026-4D93M3C01B8KFVAJ)
-- statement:
--   Formalized theorem `QuantumBirkhoffMSS.thm_q3_noncomm_raw_bridge` from **Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial** (`ARR-2026-4D93M3C01B8KFVAJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L271-L280

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_q3_noncomm_raw_bridge :
    mat3Tr (q3A q3H1) = 75 ∧ mat3Tr (q3A q3H2) = 75 ∧ mat3Tr (q3A q3H3) = 75 ∧
    0 < mat3FrobSq (mat3Comm (q3A q3H1) (q3A q3H2)) ∧
    18 * mat3D3 (q3A q3H1) (q3A q3H2) (q3A q3H3) =
      4 * (75 * 75 * 75) +
      3 * 75 * (mat3FrobSq (q3Hs q3H1) + mat3FrobSq (q3Hs q3H2) + mat3FrobSq (q3Hs q3H3)) +
      12 * (mat3Tr (mat3Mul (mat3Mul (q3Hs q3H1) (q3Hs q3H1)) (q3Hs q3H1)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H2) (q3Hs q3H2)) (q3Hs q3H2)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H3) (q3Hs q3H3)) (q3Hs q3H3))) := by sorry
