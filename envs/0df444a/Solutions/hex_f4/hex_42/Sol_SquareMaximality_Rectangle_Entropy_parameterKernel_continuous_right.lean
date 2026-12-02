-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.parameterKernel_continuous_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:11.306163+00:00
-- url     : https://prove2.me/submissions/9d5bb463-eba8-4b84-a9fe-eca7e95b0f96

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
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (u : ℝ) :
    Continuous (parameterKernel u) := by
  unfold parameterKernel
  have harg : Continuous (fun θ : ℝ => 1 + (u * Real.sin θ) ^ 2) := by
    fun_prop
  exact Real.continuous_sin.div (Real.continuous_sqrt.comp harg) fun θ => by
    positivity
end SquareMaximality.Rectangle.Entropy
