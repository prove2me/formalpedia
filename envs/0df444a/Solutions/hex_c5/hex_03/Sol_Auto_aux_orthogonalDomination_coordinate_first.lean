-- Prove2me | solution 1 for Auto.aux_orthogonalDomination_coordinate_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:53.118047+00:00
-- url     : https://prove2.me/submissions/2684b9dd-b24f-4fa7-820c-a9d8a6752041

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ x : E)
    (hα₀ : ‖α₀‖ = 1) :
    |inner ℝ x (o.rightAngleRotation α₀)| *
        |inner ℝ α₀ (o.rightAngleRotation α₁)| ≤
      |inner ℝ x α₁| + |inner ℝ x α₀| * |inner ℝ α₀ α₁| := by
  have hcoord := o.inner_mul_inner_add_areaForm_mul_areaForm α₀ x α₁
  rw [hα₀] at hcoord
  have hcoord' : (o.areaForm α₀) x * (o.areaForm α₀) α₁ =
      inner ℝ x α₁ - inner ℝ x α₀ * inner ℝ α₀ α₁ := by
    rw [real_inner_comm x α₀] at hcoord
    norm_num at hcoord
    nlinarith [hcoord]
  calc
    |inner ℝ x (o.rightAngleRotation α₀)| *
        |inner ℝ α₀ (o.rightAngleRotation α₁)| =
        |(o.areaForm α₀) x * (o.areaForm α₀) α₁| := by
          rw [real_inner_comm (o.rightAngleRotation α₀) x,
            o.inner_rightAngleRotation_left α₀ x,
            o.inner_rightAngleRotation_right α₀ α₁, abs_neg, abs_mul]
    _ = |inner ℝ x α₁ - inner ℝ x α₀ * inner ℝ α₀ α₁| := by rw [hcoord']
    _ ≤ |inner ℝ x α₁| + |inner ℝ x α₀ * inner ℝ α₀ α₁| := by
      rw [← abs_neg (inner ℝ x α₀ * inner ℝ α₀ α₁)]
      exact abs_add_le _ _
    _ = |inner ℝ x α₁| + |inner ℝ x α₀| * |inner ℝ α₀ α₁| := by rw [abs_mul]
end Auto
