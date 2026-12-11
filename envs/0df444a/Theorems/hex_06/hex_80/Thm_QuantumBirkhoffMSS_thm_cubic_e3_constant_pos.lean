-- Prove2me | Theorems.hex_06.hex_80.Thm_QuantumBirkhoffMSS_thm_cubic_e3_constant_pos
-- name    : QuantumBirkhoffMSS.thm_cubic_e3_constant_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:34:21.769736+00:00
-- url     : https://prove2.me/theorems/06800568-4a9e-5f74-b25c-8457c992ee51
-- title:
--   Thm cubic e3 constant pos: Theorem 2.1: Exact positivity of the all-(d,m) cubic stability constant numerator
-- statement:
--   Theorem 2.1: Exact positivity of the all-(d,m) cubic stability constant numerator
--       3(m-2)(d-1) - 4 >= 2 for ALL d >= 3 and ALL m >= d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_cubic_e3_constant_pos` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L284-L293

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_cubic_e3_constant_pos (d m : Nat) (hd : 3 ≤ d) (hmd : d ≤ m) :
    2 ≤ 3 * (m - 2) * (d - 1) - 4 := by sorry
