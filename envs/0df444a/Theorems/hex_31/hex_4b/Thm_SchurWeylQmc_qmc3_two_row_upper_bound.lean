-- Prove2me | Theorems.hex_31.hex_4b.Thm_SchurWeylQmc_qmc3_two_row_upper_bound
-- name    : SchurWeylQmc.qmc3_two_row_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:34.87434+00:00
-- url     : https://prove2.me/theorems/314b1c5f-d4a2-5730-a545-e20fad7fc54e
-- title:
--   Qmc3 two row upper bound: Full greedy reduction for `m3 = n3 = 0`: proves `F <= 2*a` for ALL 2-row `mu, nu`
-- statement:
--   Full greedy reduction for `m3 = n3 = 0`: proves `F <= 2*a` for ALL 2-row `mu, nu`
--       and ALL 3-row `lam` satisfying `l1 >= max(m1, n1)` and Weyl `l3 <= min(m2+n2, m1+n3, m3+n1)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_two_row_upper_bound` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L189-L244

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_two_row_upper_bound
    (m1 m2 n1 n2 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ 0) (hn : n1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + n1 + n2)
    (hab : m1 + m2 ≥ n1 + n2)
    (hdom : l1 ≥ m1 ∧ l1 ≥ n1)
    (hweyl : l3 ≤ m2 + n2 ∧ l3 ≤ n1 + n2) :
    qmc3Gain2 m1 m2 0 n1 n2 0 l1 l2 l3 ≤ 2 * (m1 + m2) := by sorry
