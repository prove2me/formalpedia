-- Prove2me | Theorems.hex_26.hex_cd.Thm_SchurWeylQmc_greedy_shift_3_to_1
-- name    : SchurWeylQmc.greedy_shift_3_to_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:03.769393+00:00
-- url     : https://prove2.me/theorems/26cd12e3-f9b4-5e1b-a6ab-a082944c02c9
-- title:
--   Greedy shift 3 to 1: Greedy transfer step 1: shifting `t >= 0` from row 3 to row 1 (when `m1 + t <= l1`)
-- statement:
--   Greedy transfer step 1: shifting `t >= 0` from row 3 to row 1 (when `m1 + t <= l1`)
--       strictly increases `2*c(m)` by `2*t*(m1 - m3 + t + 2) >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.greedy_shift_3_to_1` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L37-L46

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.greedy_shift_3_to_1 (m1 m2 m3 t : Int) (hm : m1 ≥ m3) (ht : 0 ≤ t) :
    c2_3 m1 m2 m3 ≤ c2_3 (m1 + t) m2 (m3 - t) := by sorry
