-- Prove2me | Theorems.hex_40.hex_a2.Thm_NonCommutativeEvolutionaryDynamics_int_mul_pos_of_pos
-- name    : NonCommutativeEvolutionaryDynamics.int_mul_pos_of_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:39:33.781399+00:00
-- url     : https://prove2.me/theorems/40a245bd-ab69-565a-b14b-ae29f321f888
-- title:
--   Int mul pos of pos: Constructive strict positivity of 2-variable integer product
-- statement:
--   Constructive strict positivity of 2-variable integer product.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonCommutativeEvolutionaryDynamics.int_mul_pos_of_pos` from `lean/NonCommutativeEvolutionaryDynamics.lean` (`ARR-2026-31HZQD7CW79MQ8ES`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Evolutionary Dynamics: Exact Quantum Price-Fisher Uncertainty Bounds, Even-Odd Catalan Parity Dichotomy, and the Re-Entrant Decoherence Death Va", AIRR.SCIENCE record ARR-2026-31HZQD7CW79MQ8ES, https://airr.science/papers/ARR-2026-31HZQD7CW79MQ8ES/ — lean/NonCommutativeEvolutionaryDynamics.lean#L24-L26

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem NonCommutativeEvolutionaryDynamics.int_mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
