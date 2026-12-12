-- Prove2me | Theorems.hex_3a.hex_d9.Thm_NoncommutativeTraceGeometry_heinz_frobenius_scalar_identity
-- name    : NoncommutativeTraceGeometry.heinz_frobenius_scalar_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:13:36.017603+00:00
-- url     : https://prove2.me/theorems/3ad9ca4d-85c4-5324-a356-607c131fad7d
-- title:
--   Heinz frobenius scalar identity: Theorem 3.1(a1): Exact Frobenius-difference algebraic identity underlying the Heinz sandwich
-- statement:
--   Theorem 3.1(a1): Exact Frobenius-difference algebraic identity underlying the Heinz sandwich.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.heinz_frobenius_scalar_identity` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L207-L213

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.heinz_frobenius_scalar_identity (u v : Int) :
    (u + v) ^ 2 - 4 * u * v = (u - v) ^ 2 ∧
    0 ≤ (u + v) ^ 2 - 4 * u * v := by sorry
