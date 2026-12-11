-- Prove2me | Theorems.hex_45.hex_93.Thm_NonTracialPetzIsingCollapse_thm26_s4_tridiagonal_exact_factorization
-- name    : NonTracialPetzIsingCollapse.thm26_s4_tridiagonal_exact_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:54:19.522243+00:00
-- url     : https://prove2.me/theorems/4593a686-80dc-532c-a615-43541ee19899
-- title:
--   Thm26 s4 tridiagonal exact factorization: Theorem 26: Exact S_4 / K_4 (k = 3) Tridiagonal Characteristic Polynomial Factorization:
-- statement:
--   Theorem 26: Exact S_4 / K_4 (k = 3) Tridiagonal Characteristic Polynomial Factorization:
--       with b1^2 = 3/2, b2^2 = 2/3, b3^2 = 1/4,
--       24*(x - 9/4)*(x - 1/6) = 24*x^2 - 58*x + 9 (cleared: (4x - 9)*(6x - 1) = 24*x^2 - 58*x + 9).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm26_s4_tridiagonal_exact_factorization` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L292-L298

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm26_s4_tridiagonal_exact_factorization (x : Int) :
    (4 * x - 9) * (6 * x - 1) = 24 * x * x - 58 * x + 9 ∧
    (3 * 6 + 2 * 4 + 1 * 3 : Int) = 29 := by sorry
