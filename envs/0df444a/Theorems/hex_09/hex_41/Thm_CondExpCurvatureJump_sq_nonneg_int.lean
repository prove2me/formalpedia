-- Prove2me | Theorems.hex_09.hex_41.Thm_CondExpCurvatureJump_sq_nonneg_int
-- name    : CondExpCurvatureJump.sq_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:25:26.054196+00:00
-- url     : https://prove2.me/theorems/094100c3-77d5-5163-81f8-cc924fe1f1b0
-- title:
--   Sq nonneg int: Non-negativity of the variance splitting term when `p ≥ 0` and `q ≥ 0`
-- statement:
--   Non-negativity of the variance splitting term when `p ≥ 0` and `q ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.sq_nonneg_int` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L26-L34

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.sq_nonneg_int (x : Int) : 0 ≤ x * x := by sorry
