-- Prove2me | Theorems.hex_18.hex_d5.Thm_QuantumKineticProofreading_int_sq_nonneg
-- name    : QuantumKineticProofreading.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:29:34.125883+00:00
-- url     : https://prove2.me/theorems/18d5c230-db9d-509a-a3ad-731c17455a67
-- title:
--   Int sq nonneg (ARR-2026-5XW1JR6MZP9X98SA)
-- statement:
--   Formalized theorem `QuantumKineticProofreading.int_sq_nonneg` from **Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant N=2 Error Domes, and Fano Dark-State Annihilation** (`ARR-2026-5XW1JR6MZP9X98SA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L14-L22

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
