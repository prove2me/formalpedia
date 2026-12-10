-- Prove2me | Theorems.hex_3b.hex_dc.Thm_QuantumMolecularMotors_T16_drive_amgm_exact_deficit
-- name    : QuantumMolecularMotors.T16_drive_amgm_exact_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:11:31.371975+00:00
-- url     : https://prove2.me/theorems/3bdcd3ff-915b-52d7-b809-05aa2170410a
-- title:
--   T16 drive amgm exact deficit: T16: Exact denominator AM-GM bound for drive y: (A^2 + A*y + d^2)^2 >= 4*A*y*(A^2 + d^2)
-- statement:
--   T16: Exact denominator AM-GM bound for drive y: (A^2 + A*y + d^2)^2 >= 4*A*y*(A^2 + d^2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T16_drive_amgm_exact_deficit` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L187-L196

theorem QuantumMolecularMotors.T16_drive_amgm_exact_deficit (A d y : Int) :
    (A * A + A * y + d * d) * (A * A + A * y + d * d) - 4 * (A * y) * (A * A + d * d)
      = ((A * A + d * d) - A * y) * ((A * A + d * d) - A * y) := by sorry
