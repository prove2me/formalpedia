-- Prove2me | Theorems.hex_15.hex_98.Thm_QuantumChemotaxis_T14_envelope_turning_point
-- name    : QuantumChemotaxis.T14_envelope_turning_point
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:53:55.751788+00:00
-- url     : https://prove2.me/theorems/15988beb-80f5-5ed7-9578-6f48138bda41
-- title:
--   T14 envelope turning point: T14: Envelope Theorem turning point at A = 1, d = 0:
-- statement:
--   T14: Envelope Theorem turning point at A = 1, d = 0:
--       y*(r) = 1/2 solves y^2 + (2 + 4*r^2)*y + 1 - 5*r^2 = 0 iff 4*r^2 = 3 (r^2 = 3/4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T14_envelope_turning_point` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L231-L236

theorem QuantumChemotaxis.T14_envelope_turning_point (rn rd : Int) :
    rd * rd + 2 * (2 * (rd * rd) + 4 * (rn * rn)) + 4 * (rd * rd - 5 * (rn * rn)) =
    3 * (3 * (rd * rd) - 4 * (rn * rn)) := by sorry
