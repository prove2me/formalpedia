-- Prove2me | Theorems.hex_20.hex_8c.Thm_SchurWeylQmc_qmc3_case_weyl_boundary
-- name    : SchurWeylQmc.qmc3_case_weyl_boundary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:34.921978+00:00
-- url     : https://prove2.me/theorems/208c6f5c-a87d-51cc-a895-a792f83a8aaf
-- title:
--   Qmc3 case weyl boundary: Boundary Case 1a: `m3 = n3 = 0` and `l3 = m2 + n2` (Weyl boundary)
-- statement:
--   Boundary Case 1a: `m3 = n3 = 0` and `l3 = m2 + n2` (Weyl boundary).
--       Exact identity: `2*a - F = 2*(l1 - n1)*(l1 - m1 + 1) + 2*n2*(m2 - 1)` when `m2 >= 1`,
--       and `2*a - F = 2*(l1 - b) + 2*(l1 - m1)*(l1 - n1)` in general (which is `>= 0` when `m2 = 0`
--       because `l1 >= m1 = a >= b`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_case_weyl_boundary` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L72-L101

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_case_weyl_boundary
    (m1 m2 n1 n2 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ 0) (hn : n1 ≥ n2 ∧ n2 ≥ 0)
    (_hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + n1 + n2)
    (hab : m1 + m2 ≥ n1 + n2)
    (hdom : l1 ≥ m1 ∧ l1 ≥ n1)
    (hweyl : l3 = m2 + n2) :
    qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3 ≤ 2 * (m1 + m2) := by sorry
