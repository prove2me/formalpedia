-- Prove2me | Theorems.hex_23.hex_1e.Thm_QuantumMolecularMotors_T03_enaqt_exact_saturation
-- name    : QuantumMolecularMotors.T03_enaqt_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:08:35.347031+00:00
-- url     : https://prove2.me/theorems/231e2d54-91e1-550e-b4e7-ae5dc8eec55f
-- title:
--   T03 enaqt exact saturation: T03: Exact ENAQT saturation at A = d: A*(2*d + y) = A^2 + A*y + d^2
-- statement:
--   T03: Exact ENAQT saturation at A = d: A*(2*d + y) = A^2 + A*y + d^2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T03_enaqt_exact_saturation` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L79-L85

theorem QuantumMolecularMotors.T03_enaqt_exact_saturation (d y : Int) :
    d * (2 * d + y) = d * d + d * y + d * d := by sorry
