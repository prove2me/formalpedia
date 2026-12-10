-- Prove2me | Theorems.hex_1d.hex_e7.Thm_QuantumMolecularMotors_T26_ps_window_strictly_below_four
-- name    : QuantumMolecularMotors.T26_ps_window_strictly_below_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:11:55.242223+00:00
-- url     : https://prove2.me/theorems/1de7dfb2-c888-5383-bf76-1e93165df047
-- title:
--   T26 ps window strictly below four: T26: Consequence: for ALL A >= 0, A^2*(6 - A) < 4*(6 + A) (so d_PS^2(A) < 4 strictly for ALL dephasing!)
-- statement:
--   T26: Consequence: for ALL A >= 0, A^2*(6 - A) < 4*(6 + A) (so d_PS^2(A) < 4 strictly for ALL dephasing!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T26_ps_window_strictly_below_four` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L319-L326

theorem QuantumMolecularMotors.T26_ps_window_strictly_below_four (A : Int) (hA : 0 ≤ A) :
    (A * A) * (6 - A) < 4 * (6 + A) := by sorry
