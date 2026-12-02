-- Prove2me | Theorems.hex_11.hex_91.Thm_SquareMaximality_Rectangle_AnalyticInputs_diagonal_step_strict
-- name    : SquareMaximality.Rectangle.AnalyticInputs.diagonal_step_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:30.430205+00:00
-- url     : https://prove2.me/theorems/11916127-6a68-5656-8c7c-02ddf4d6f42f
-- title:
--   Analytic Inputs: diagonal step strict
-- statement:
--   One strict diagonal increment.  This packages exactly the calculation using
--   `R_a(a) < 1/32`, `R_{a+1}(a) < 1/4`, and `1/32 + 1/4 < 2α`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L202-L228
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L202-L228

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.diagonal_step_strict (h : AnalyticInputs κ) {a : ℕ} (ha : 0 < a) :
    Real.log (tauRect (a + 1) (a + 1) : ℝ) -
        Real.log (tauRect a a : ℝ) <
      (2 * (a : ℝ) + 1) * κ := by sorry
