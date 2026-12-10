-- Prove2me | Theorems.hex_29.hex_c9.Thm_QuantumMolecularMotors_mul_add_sq
-- name    : QuantumMolecularMotors.mul_add_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:08:24.299463+00:00
-- url     : https://prove2.me/theorems/29c9a2be-d728-5c64-be51-6a6ca9ae0ad0
-- title:
--   Mul add sq (ARR-2026-4899RBAM2J9CPTJD)
-- statement:
--   Formalized theorem `QuantumMolecularMotors.mul_add_sq` from **Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Breaking** (`ARR-2026-4899RBAM2J9CPTJD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L36-L45

theorem QuantumMolecularMotors.mul_add_sq (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by sorry
