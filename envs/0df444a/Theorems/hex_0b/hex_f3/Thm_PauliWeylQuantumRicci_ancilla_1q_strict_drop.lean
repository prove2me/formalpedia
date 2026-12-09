-- Prove2me | Theorems.hex_0b.hex_f3.Thm_PauliWeylQuantumRicci_ancilla_1q_strict_drop
-- name    : PauliWeylQuantumRicci.ancilla_1q_strict_drop
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:37:03.004887+00:00
-- url     : https://prove2.me/theorems/0bf34fcc-493a-5053-a6f5-eb00ebef660f
-- title:
--   Ancilla 1q strict drop: Theorem 14 (Unconditional Strict Curvature Drop for All `w1 ≥ w2 > 0, w3 > 0`):
-- statement:
--   Theorem 14 (Unconditional Strict Curvature Drop for All `w1 ≥ w2 > 0, w3 > 0`):
--       Both `A1(b,c) > 0` and `B1(b,c) < 2(w2 + w3) A1(b,c)` hold strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.ancilla_1q_strict_drop` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L308-L344

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.ancilla_1q_strict_drop (w1 w2 w3 : Int)
    (hw12 : w2 ≤ w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    let K := w1 * (w1 - w2 + w3)
    let b := K + 2 * w2 * w3
    let c := K
    0 < ancillaA1 w1 w2 w3 b c ∧
    ancillaB1 w1 w2 w3 b c < 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c := by sorry
