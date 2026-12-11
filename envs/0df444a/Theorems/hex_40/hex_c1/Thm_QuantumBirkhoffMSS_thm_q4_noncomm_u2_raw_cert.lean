-- Prove2me | Theorems.hex_40.hex_c1.Thm_QuantumBirkhoffMSS_thm_q4_noncomm_u2_raw_cert
-- name    : QuantumBirkhoffMSS.thm_q4_noncomm_u2_raw_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:35:34.500841+00:00
-- url     : https://prove2.me/theorems/40c19cd7-2f02-5041-8b9e-6747a934686d
-- title:
--   Thm q4 noncomm u2 raw cert (ARR-2026-4D93M3C01B8KFVAJ)
-- statement:
--   Formalized theorem `QuantumBirkhoffMSS.thm_q4_noncomm_u2_raw_cert` from **Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial** (`ARR-2026-4D93M3C01B8KFVAJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L504-L511

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_q4_noncomm_u2_raw_cert :
    mat4FrobSq (mat4Sub (mat4Add (mat4Add rotB0 rotB1) (mat4Add rotB2 rotB3)) (mat4Id 50)) = 0 ∧
    mat4Tr rotB0 = 50 ∧ mat4Tr rotB1 = 50 ∧ mat4Tr rotB2 = 50 ∧ mat4Tr rotB3 = 50 ∧
    mat4FrobSq (mat4Comm rotB0 rotB2) = 180000 ∧
    mat4D4 rotB0 rotB1 rotB2 rotB3 = 781250 ∧
    (mat4FrobSq (rotH rotB0) + mat4FrobSq (rotH rotB1) +
     mat4FrobSq (rotH rotB2) + mat4FrobSq (rotH rotB3)) = 10000 := by sorry
