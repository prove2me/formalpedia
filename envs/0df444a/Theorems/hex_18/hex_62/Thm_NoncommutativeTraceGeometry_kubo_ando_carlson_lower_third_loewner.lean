-- Prove2me | Theorems.hex_18.hex_62.Thm_NoncommutativeTraceGeometry_kubo_ando_carlson_lower_third_loewner
-- name    : NoncommutativeTraceGeometry.kubo_ando_carlson_lower_third_loewner
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:14:57.920436+00:00
-- url     : https://prove2.me/theorems/18626c18-d727-5d4b-9f93-4246f753662c
-- title:
--   Kubo ando carlson lower third loewner: Theorem 6.1(c2): Exact degree-7 polynomial Taylor certificate for x*(2 + cosh x) - 3*sinh x
-- statement:
--   Theorem 6.1(c2): Exact degree-7 polynomial Taylor certificate for x*(2 + cosh x) - 3*sinh x
--       (5040 * truncation = 84*x^5 + 4*x^7 >= 0 for x >= 0) paired with the lower-third identity
--       3*(M - L) - 6*(L - G) = 3*(M + 2*G - 3*L).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.kubo_ando_carlson_lower_third_loewner` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L621-L648

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.kubo_ando_carlson_lower_third_loewner
    (x G L M : Int) (hx : 0 ≤ x) (hGL : G ≤ L) (hCarlson : 3 * L ≤ M + 2 * G) :
    x * (10080 + 5040 + 2520 * x ^ 2 + 210 * x ^ 4 + 7 * x ^ 6)
      - 3 * (5040 * x + 840 * x ^ 3 + 42 * x ^ 5 + x ^ 7)
      = 4 * x ^ 5 * (21 + x ^ 2) ∧
    0 ≤ 4 * x ^ 5 * (21 + x ^ 2) ∧
    2 * (L - G) ≤ M - L ∧
    0 ≤ M - L := by sorry
