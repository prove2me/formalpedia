-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_cut_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:36.425167+00:00
-- url     : https://prove2.me/submissions/17b4cd3a-ee84-428d-89b6-7010efa5d16d

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_11.hex_b1.Thm_UnitaryProducts_Prose_chord_mem_slitPlane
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
open UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (him : (1 + u • (z - 1)).im = 0) :
    (u = 0 ∨ (0 < u ∧ z.im = 0 ∧ 0 < z.re)) ∧
      0 < (1 + u • (z - 1)).re := by
  have hi : u * z.im = 0 := by simpa using him
  have hm := chord_mem_slitPlane hz hu
  have hre := (Complex.mem_slitPlane_iff.mp hm).resolve_right (not_not.mpr him)
  refine ⟨?_, hre⟩
  by_cases h0 : u = 0
  · exact Or.inl h0
  · have hzi : z.im = 0 := (mul_eq_zero.mp hi).resolve_left h0
    exact Or.inr ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hzi,
      (Complex.mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr hzi)⟩
end UnitaryProducts.Prose
