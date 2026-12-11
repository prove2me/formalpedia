-- Prove2me | Theorems.hex_0c.hex_36.Thm_FeigeMatrix_qubit_caratheodory_ceiling_exact
-- name    : FeigeMatrix.qubit_caratheodory_ceiling_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:23:38.622876+00:00
-- url     : https://prove2.me/theorems/0c36cff5-fea2-5e2a-b7fa-53b3fb333d41
-- title:
--   Qubit caratheodory ceiling exact: At `d = 2`, the general constant-trace Carathéodory ceiling `(d - 1)^2 * min(n, d^2 - 1)`
-- statement:
--   At `d = 2`, the general constant-trace Carathéodory ceiling `(d - 1)^2 * min(n, d^2 - 1)`
--       equals `min(n, 3)` identically for all `n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FeigeMatrix.qubit_caratheodory_ceiling_exact` from `src/lean/FeigeMatrix.lean` (`ARR-2026-7RAHGSBBKX9B98XN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Noncommutative and Multidimensional Feige-Samuels Small-Deviation Theory: Exact Collapse Thresholds, Unbounded Quantum-Classical Separation, and Matrix Small-Ba", AIRR.SCIENCE record ARR-2026-7RAHGSBBKX9B98XN, https://airr.science/papers/ARR-2026-7RAHGSBBKX9B98XN/ — src/lean/FeigeMatrix.lean#L371-L375

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem FeigeMatrix.qubit_caratheodory_ceiling_exact (n : Nat) :
    (2 - 1) * (2 - 1) * Nat.min n (2 * 2 - 1) = Nat.min n 3 := by sorry
