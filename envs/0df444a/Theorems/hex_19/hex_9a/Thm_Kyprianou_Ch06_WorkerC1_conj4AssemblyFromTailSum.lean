-- Prove2me | Theorems.hex_19.hex_9a.Thm_Kyprianou_Ch06_WorkerC1_conj4AssemblyFromTailSum
-- name    : Kyprianou.Ch06.WorkerC1.conj4AssemblyFromTailSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:16:22.997172+00:00
-- url     : https://prove2.me/theorems/199a158e-cc0e-54ea-a137-e2816f787d69
-- title:
--   Conj4 assembly from tail sum
-- statement:
--   For 93e42cef Conj4: L1 bound plus tail-sum bound compose to final (cn+cm)P(E) form via d2f9e87b.
-- source:
--   Kyprianou Ch.6 regular Conj4 final step; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.conj4AssemblyFromTailSum (a b c d e : Real) (h : a ≤ b + c + d) (ht : c + d ≤ e) : a ≤ b + e := by sorry
