-- Prove2me | Theorems.hex_07.hex_3f.Thm_SquareMaximality_Rectangle_Entropy_hasDerivAt_arcsin_cos_antiderivative
-- name    : SquareMaximality.Rectangle.Entropy.hasDerivAt_arcsin_cos_antiderivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:16.548201+00:00
-- url     : https://prove2.me/theorems/073f7a39-0cd0-587e-8e3a-fc6adf4edc94
-- title:
--   Entropy: has Deriv At arcsin cos antiderivative
-- statement:
--   The explicit antiderivative used to evaluate the trigonometric parameter
--   integral.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L182-L236
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L182-L236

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

theorem SquareMaximality.Rectangle.Entropy.hasDerivAt_arcsin_cos_antiderivative {u : ℝ} (hu : u ≠ 0) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        -Real.arcsin (u * Real.cos t / Real.sqrt (1 + u ^ 2)) / u)
      (parameterKernel u θ) θ := by sorry
