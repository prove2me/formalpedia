-- Prove2me | Theorems.hex_16.hex_7e.Thm_NonTracialPetzIsingCollapse_thm09_h01_difference_linear_in_rho2
-- name    : NonTracialPetzIsingCollapse.thm09_h01_difference_linear_in_rho2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:52:45.642834+00:00
-- url     : https://prove2.me/theorems/167e8862-bbbc-5d35-91b5-94b8c4a9872c
-- title:
--   Thm09 h01 difference linear in rho2: Theorem 9: Exact Linear Decomposition of h01Num in r2 = m_f / (2q(1-q)):
-- statement:
--   Theorem 9: Exact Linear Decomposition of h01Num in r2 = m_f / (2q(1-q)):
--       h01Num(b, c, u, s, r2_1) - h01Num(b, c, u, s, r2_2) = (b*u - s)*(r2_1 - r2_2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm09_h01_difference_linear_in_rho2` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L112-L117

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm09_h01_difference_linear_in_rho2 (b c u s r1 r2 : Int) :
    h01Num b c u s r1 - h01Num b c u s r2 = (b * u - s) * (r1 - r2) := by sorry
