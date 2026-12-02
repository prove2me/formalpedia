-- Prove2me | Theorems.hex_01.hex_71.Thm_SquareMaximality_Rectangle_Entropy_integral_catalanIntegralTerm_restrict
-- name    : SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:51.51769+00:00
-- url     : https://prove2.me/theorems/01710351-6590-50a2-9ed5-b0c8b19c4a96
-- title:
--   Entropy: integral catalan Integral Term restrict
-- statement:
--   The Entropy construction uses the integral catalan Integral Term restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L372-L376
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L372-L376

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid

theorem SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm_restrict (n : ℕ) :
    (∫ u, catalanIntegralTerm n u ∂(volume.restrict (Ioc (0 : ℝ) 1))) =
      (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by sorry
