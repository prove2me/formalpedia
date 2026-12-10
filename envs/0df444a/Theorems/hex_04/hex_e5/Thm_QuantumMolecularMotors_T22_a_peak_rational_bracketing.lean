-- Prove2me | Theorems.hex_04.hex_e5.Thm_QuantumMolecularMotors_T22_a_peak_rational_bracketing
-- name    : QuantumMolecularMotors.T22_a_peak_rational_bracketing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:10:03.973104+00:00
-- url     : https://prove2.me/theorems/04e5970f-57f5-5fe7-83f1-6525fb1fb2f2
-- title:
--   T22 a peak rational bracketing
-- statement:
--   T22: Exact location of A_peak = 3*sqrt(5) - 3 in (37/10, 371/100): A^2 + 6*A - 36 < 0 at A = 37/10 and > 0 at A = 371/100!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T22_a_peak_rational_bracketing` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L264-L267

theorem QuantumMolecularMotors.T22_a_peak_rational_bracketing :
    37 * 37 + 6 * 37 * 10 < 36 * 100 ∧
    371 * 371 + 6 * 371 * 100 > 36 * 10000 := by sorry
