-- Prove2me | Theorems.hex_27.hex_80.Thm_QuantumMolecularMotors_mul_sub_sq
-- name    : QuantumMolecularMotors.mul_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:08:18.017322+00:00
-- url     : https://prove2.me/theorems/27800ac0-5b21-543a-9374-72581d65a892
-- title:
--   Mul sub sq (ARR-2026-4899RBAM2J9CPTJD)
-- statement:
--   Formalized theorem `QuantumMolecularMotors.mul_sub_sq` from **Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Breaking** (`ARR-2026-4899RBAM2J9CPTJD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L25-L34

theorem QuantumMolecularMotors.mul_sub_sq (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by sorry
