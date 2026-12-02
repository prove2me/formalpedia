-- Prove2me | solution 1 for UnitaryProducts.walkLogSlope_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:26.038703+00:00
-- url     : https://prove2.me/submissions/b4ab77ec-d60c-4aeb-ade8-5e04a0eccac2

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_c1.hex_8e.Thm_UnitaryProducts_walkLogSlope_zero
public import Theorems.hex_97.hex_72.Thm_UnitaryProducts_walkLogSlope_eq_sinBound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
namespace UnitaryProducts
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (if w = 0 then 1 else (w / 2) / Real.sin (w / 2)) = walkLogSlope w := by
  rcases eq_or_lt_of_le hw0 with h | h
  · subst w; simp [walkLogSlope_zero]
  · rw [if_neg h.ne', walkLogSlope_eq_sinBound h hw, sinBound]
end UnitaryProducts
