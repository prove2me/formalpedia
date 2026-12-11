-- Prove2me | Theorems.hex_46.hex_ef.Thm_SchurWeylQmc_qmc3_case_m1_eq_l1_n2_zero
-- name    : SchurWeylQmc.qmc3_case_m1_eq_l1_n2_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:43.903608+00:00
-- url     : https://prove2.me/theorems/46ef8b57-d4cc-5d31-a72c-fa2006aead8d
-- title:
--   Qmc3 case m1 eq l1 n2 zero: Boundary Case 1b: `m3 = n3 = 0`, `m1 = l1`, `n2 = 0` (`n1 = b`)
-- statement:
--   Boundary Case 1b: `m3 = n3 = 0`, `m1 = l1`, `n2 = 0` (`n1 = b`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_case_m1_eq_l1_n2_zero` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L103-L118

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_case_m1_eq_l1_n2_zero
    (m2 b l1 l2 l3 : Int)
    (_hm : l1 ≥ m2 ∧ m2 ≥ 0) (hb : b ≥ 0 ∧ l1 ≥ b)
    (_hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = l1 + m2 + b)
    (hweyl : l3 ≤ m2) (hweyl_b : l3 ≤ b) :
    qmc3Gain2 l1 m2 0 b 0 0 l1 l2 l3 ≤ 2 * (l1 + m2) := by sorry
