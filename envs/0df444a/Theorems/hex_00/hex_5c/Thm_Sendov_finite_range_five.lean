-- Prove2me | Theorems.hex_00.hex_5c.Thm_Sendov_finite_range_five
-- name    : Sendov.finite_range_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:13:01.558213+00:00
-- url     : https://prove2.me/theorems/005c6a48-cbd6-4017-9f0a-67422ff6bb4d
-- title:
--   Sendov: finite range five
-- statement:
--   **The finite-range claim in degree five.**
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree5.lean#L93-L113
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree5.lean#L93-L113

import Definitions.hex_3d.hex_d5.Def_Sendov_FiniteRange_Moments
import Definitions.hex_63.hex_0c.Def_Sendov_FiniteRange_OddBound
import Definitions.hex_a1.hex_85.Def_Sendov_FiniteRange_Degree5
set_option autoImplicit false
open Sendov
open MeasureTheory
variable {α : ℝ}

theorem Sendov.finite_range_five (hα : 0 ≤ α) (hfeas : c 5 α ^ 2 ≤ A 5 α) : R 5 α < 1 := by sorry
