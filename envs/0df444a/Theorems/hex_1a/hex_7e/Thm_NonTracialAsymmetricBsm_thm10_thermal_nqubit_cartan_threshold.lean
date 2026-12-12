-- Prove2me | Theorems.hex_1a.hex_7e.Thm_NonTracialAsymmetricBsm_thm10_thermal_nqubit_cartan_threshold
-- name    : NonTracialAsymmetricBsm.thm10_thermal_nqubit_cartan_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:26.624695+00:00
-- url     : https://prove2.me/theorems/1a7ea42a-a6d2-572c-81dd-5e1e7a85b18f
-- title:
--   Thm10 thermal nqubit cartan threshold: Theorem 10 (Ground-State vs Excited-State Cartan Dominance for All n >= 2, b >= a > 0):
-- statement:
--   Theorem 10 (Ground-State vs Excited-State Cartan Dominance for All n >= 2, b >= a > 0):
--       For P = 2^(n-1) >= 2:
--         lam(all-1) - lam(all-0) = (b - a)*(P - 1)/P >= 0,
--         lam(all-0) = (P*a - (P - 2)*b)/(2*P),
--       which is > 0 at n=2 (P=2) for all b, and flips strictly negative for n >= 3 (P >= 4)
--       iff (P - 2)*b > P*a!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm10_thermal_nqubit_cartan_threshold` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L228-L244

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm10_thermal_nqubit_cartan_threshold (a b P : Int)
    (hb : a ≤ b) (hP : 2 ≤ P) :
    0 ≤ (P * b - (P - 2) * a) - (P * a - (P - 2) * b) ∧
    (P = 2 → P * a - (P - 2) * b = 2 * a) ∧
    (4 ≤ P → ((P * a - (P - 2) * b < 0) ↔ P * a < (P - 2) * b)) := by sorry
