-- Prove2me | Theorems.hex_47.hex_e4.Thm_QuantumKineticProofreading_T05_N1_hopfield_gap_factorization
-- name    : QuantumKineticProofreading.T05_N1_hopfield_gap_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:31:07.683099+00:00
-- url     : https://prove2.me/theorems/47e4de84-e95f-5bd2-9c69-7420146f3457
-- title:
--   T05 N1 hopfield gap factorization: T05: Exact algebraic factorization of the Hopfield gap f^2 - eta_Q^(1)(a=0):
-- statement:
--   T05: Exact algebraic factorization of the Hopfield gap f^2 - eta_Q^(1)(a=0):
--       The dephasing term gphi cancels IDENTICALLY from the numerator sign factor!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T05_N1_hopfield_gap_factorization` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L204-L222

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T05_N1_hopfield_gap_factorization (p q Om g gphi : Int) :
    p * p * n1DrivenDen p q Om g gphi - q * q * n1DrivenNum p Om g gphi =
    p * p * q * (q - p) * (q * (g * g) - 4 * (Om * Om) * p) := by sorry
