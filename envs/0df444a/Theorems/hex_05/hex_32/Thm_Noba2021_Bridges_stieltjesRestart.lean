-- Prove2me | Theorems.hex_05.hex_32.Thm_Noba2021_Bridges_stieltjesRestart
-- name    : Noba2021.Bridges.stieltjesRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:14:05.346549+00:00
-- url     : https://prove2.me/theorems/05322b8c-56b9-5f13-8f55-af7e2006b3bf
-- title:
--   Stieltjes regulator restarted at a deterministic time
-- statement:
--   Subtracting cumulative cash at the restart time restricts the cash measure to times strictly after the restart.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesRestart (A : StieltjesFunction ℝ) (s : ℝ) :
    ∃ B : StieltjesFunction ℝ,
      (∀ t, B t = max 0 (A t - A s)) ∧ B.measure = A.measure.restrict (Ioi s) := by sorry
