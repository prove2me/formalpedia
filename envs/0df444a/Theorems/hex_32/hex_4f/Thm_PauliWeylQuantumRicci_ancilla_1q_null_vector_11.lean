-- Prove2me | Theorems.hex_32.hex_4f.Thm_PauliWeylQuantumRicci_ancilla_1q_null_vector_11
-- name    : PauliWeylQuantumRicci.ancilla_1q_null_vector_11
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:34:08.87511+00:00
-- url     : https://prove2.me/theorems/324f191b-dfaf-5248-83d1-b6cd4c2877d9
-- title:
--   Ancilla 1q null vector 11: Theorem 12 (Exact Null Vector `(1, 1)`):
-- statement:
--   Theorem 12 (Exact Null Vector `(1, 1)`):
--       `(1, 1)^T D (1, 1) = 0` identically for all `(w1, w2, w3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.ancilla_1q_null_vector_11` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L288-L293

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.ancilla_1q_null_vector_11 (w1 w2 w3 : Int) :
    ancillaD00 w1 w2 w3 + 2 * ancillaD01 w1 w2 w3 + ancillaD11 w1 w2 w3 = 0 := by sorry
