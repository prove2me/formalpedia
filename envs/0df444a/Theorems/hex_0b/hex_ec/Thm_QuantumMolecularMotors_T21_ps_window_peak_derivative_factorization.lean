-- Prove2me | Theorems.hex_0b.hex_ec.Thm_QuantumMolecularMotors_T21_ps_window_peak_derivative_factorization
-- name    : QuantumMolecularMotors.T21_ps_window_peak_derivative_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:09:57.751523+00:00
-- url     : https://prove2.me/theorems/0becba3d-1930-5a8c-9abc-c5fd175d1ff9
-- title:
--   T21 ps window peak derivative factorization
-- statement:
--   T21: Derivative numerator of d_PS^2(A) = A^2*(6-A)/(6+A) factors as -2*A*(A^2 + 6*A - 36)! (12*A - 3*A^2)*(6 + A) - A^2*(6 - A) = -2*A*(A^2 + 6*A - 36)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T21_ps_window_peak_derivative_factorization` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L245-L260

theorem QuantumMolecularMotors.T21_ps_window_peak_derivative_factorization (A : Int) :
    (12 * A - 3 * (A * A)) * (6 + A) - (A * A) * (6 - A)
      = -(2 * A * (A * A + 6 * A - 36)) := by sorry
