-- Prove2me | Theorems.hex_3e.hex_52.Thm_ForgottenOrderV2_weyl_adjacent_gap_bound
-- name    : ForgottenOrderV2.weyl_adjacent_gap_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:15.617025+00:00
-- url     : https://prove2.me/theorems/3e52a8f5-2c55-5ced-acae-3da4c08b420e
-- title:
--   Weyl adjacent gap bound: Weyl adjacent-gap step (core of Theorem 3.1 lower bound):
-- statement:
--   Weyl adjacent-gap step (core of Theorem 3.1 lower bound):
--   If `q1 >= q2 >= 0` and `m1 >= m2 >= m3` obey the Weyl inequalities
--   `m1 <= q1`, `-q2 <= m2 <= q2`, `m3 >= -q1`, then
--   `max(m1 - m2, m2 - m3) <= q1 + q2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.weyl_adjacent_gap_bound` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L61-L71

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.weyl_adjacent_gap_bound (q1 q2 m1 m2 m3 : Int)
    (hm1 : m1 ≤ q1) (hm2l : -q2 ≤ m2) (hm2u : m2 ≤ q2) (hm3 : -q1 ≤ m3) :
    imax (m1 - m2) (m2 - m3) ≤ q1 + q2 := by sorry
