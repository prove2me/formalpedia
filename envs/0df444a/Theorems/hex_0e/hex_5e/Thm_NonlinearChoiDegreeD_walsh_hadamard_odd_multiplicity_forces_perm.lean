-- Prove2me | Theorems.hex_0e.hex_5e.Thm_NonlinearChoiDegreeD_walsh_hadamard_odd_multiplicity_forces_perm
-- name    : NonlinearChoiDegreeD.walsh_hadamard_odd_multiplicity_forces_perm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:37.596638+00:00
-- url     : https://prove2.me/theorems/0e5e460c-194a-5d89-964d-f5f523020068
-- title:
--   Walsh hadamard odd multiplicity forces perm: Core Theorem 2.1 Combinatorial Engine (ALL degrees d >= 1):
-- statement:
--   Core Theorem 2.1 Combinatorial Engine (ALL degrees d >= 1):
--       For any tuple of multiplicities `(m_1, m_2, ..., m_d)` summing to `d = 1 + tail.length`,
--       if `m_2, ..., m_d` are all odd (the exact condition for non-vanishing under Z_2^{d-1}
--       Walsh-Hadamard sign-averaging), then `m_1 = 1` AND `m_2 = ... = m_d = 1`
--       (so only permutations in `S_d` survive!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.walsh_hadamard_odd_multiplicity_forces_perm` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L56-L76

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.walsh_hadamard_odd_multiplicity_forces_perm (m1 : Nat) (tail : List Nat)
    (hsum : m1 + sumNat tail = 1 + tail.length)
    (hodd : allOdd tail) :
    m1 = 1 ∧ allOne tail := by sorry
