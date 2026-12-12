-- Prove2me | Theorems.hex_20.hex_d8.Thm_QuantumKineticProofreading_int_sq_pos
-- name    : QuantumKineticProofreading.int_sq_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:29:45.033721+00:00
-- url     : https://prove2.me/theorems/20d8bbff-dff0-59ae-ac44-0399cd4c4eac
-- title:
--   Int sq pos (ARR-2026-5XW1JR6MZP9X98SA)
-- statement:
--   Formalized theorem `QuantumKineticProofreading.int_sq_pos` from **Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant N=2 Error Domes, and Fano Dark-State Annihilation** (`ARR-2026-5XW1JR6MZP9X98SA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L24-L32

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by sorry
