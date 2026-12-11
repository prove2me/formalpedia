-- Prove2me | Theorems.hex_44.hex_9d.Thm_SchurWeylQmc_qmc3_case_m_saturated_two_rows
-- name    : SchurWeylQmc.qmc3_case_m_saturated_two_rows
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:04.107408+00:00
-- url     : https://prove2.me/theorems/449dd496-332e-5875-b040-c5a054d478f1
-- title:
--   Qmc3 case m saturated two rows: Boundary Case 2: `m = (l1, l1, m3)` with `m3 >= 0` (the only case where greedy
-- statement:
--   Boundary Case 2: `m = (l1, l1, m3)` with `m3 >= 0` (the only case where greedy
--       elimination cannot drive `m3` to `0`). Here `l1 = l2` and `l3 = m3 + b`, giving
--       `2*a - F >= 2*m3*b + 6*m3 >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_case_m_saturated_two_rows` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L162-L187

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_case_m_saturated_two_rows
    (m3 n1 n2 n3 l1 l3 : Int)
    (hm3 : m3 ≥ 0 ∧ l1 ≥ m3)
    (hn : n1 ≥ n2 ∧ n2 ≥ n3 ∧ n3 ≥ 0)
    (hl : l1 ≥ l3 ∧ l3 ≥ 0)
    (hsum : 2 * l1 + l3 = 2 * l1 + m3 + (n1 + n2 + n3)) :
    qmc3Gain2 l1 l1 m3 n1 n2 n3 l1 l1 l3 ≤ 2 * (2 * l1 + m3) := by sorry
