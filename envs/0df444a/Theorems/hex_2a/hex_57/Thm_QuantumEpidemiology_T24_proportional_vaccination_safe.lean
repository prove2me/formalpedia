-- Prove2me | Theorems.hex_2a.hex_57.Thm_QuantumEpidemiology_T24_proportional_vaccination_safe
-- name    : QuantumEpidemiology.T24_proportional_vaccination_safe
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:19:50.539627+00:00
-- url     : https://prove2.me/theorems/2a5742ee-3e41-5071-8d77-257d5c02e21d
-- title:
--   T24 proportional vaccination safe: T24: Safe proportional vaccination remedy: scaling S_vac = (1 - p) S_0 scales R0_Q linearly
-- statement:
--   T24: Safe proportional vaccination remedy: scaling S_vac = (1 - p) S_0 scales R0_Q linearly
--       by (1 - p), so for 0 < p <= 1 and R0_0 > 0, R0_vac < R0_0 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T24_proportional_vaccination_safe` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L386-L393

theorem QuantumEpidemiology.T24_proportional_vaccination_safe (R0 pNum pDen : Int)
    (hR : 0 < R0) (hp : 0 < pNum) (_hD : pNum ≤ pDen) :
    R0 * (pDen - pNum) < R0 * pDen := by sorry
