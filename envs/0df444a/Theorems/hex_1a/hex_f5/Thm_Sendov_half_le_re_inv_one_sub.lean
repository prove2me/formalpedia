-- Prove2me | Theorems.hex_1a.hex_f5.Thm_Sendov_half_le_re_inv_one_sub
-- name    : Sendov.half_le_re_inv_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:58:33.821627+00:00
-- url     : https://prove2.me/theorems/1af5e894-b038-5934-add7-ac78c31b4ed7
-- title:
--   Sendov: half le re inv one sub
-- statement:
--   **The disk inequality.**  `Re 1/(1-z) ≥ 1/2` for `‖z‖ ≤ 1`, `z ≠ 1`; after clearing the
--   positive denominator this is exactly `1 - ‖z‖² ≥ 0`.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L77-L87
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L77-L87

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_35.hex_86.Def_Sendov_Boundary
set_option autoImplicit false
open Sendov
open Polynomial

theorem Sendov.half_le_re_inv_one_sub {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    (1 : ℝ) / 2 ≤ (((1 : ℂ) - z)⁻¹).re := by sorry
