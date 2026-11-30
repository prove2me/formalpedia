-- Prove2me | solution 1 for Auto.aux_orthogonalDomination_coordinate_second
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:25.477106+00:00
-- url     : https://prove2.me/submissions/380d66c0-f083-40ed-93c1-d6c3fc272bea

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
    |inner ℝ x (o.rightAngleRotation α₁)| ≤
      |inner ℝ α₀ (o.rightAngleRotation α₁)| * |inner ℝ x α₀| +
        |inner ℝ α₀ α₁| * |inner ℝ x (o.rightAngleRotation α₀)| := by
  have hcoord := o.inner_mul_inner_add_areaForm_mul_areaForm α₀ x
    (o.rightAngleRotation α₁)
  rw [hα₀, o.areaForm_rightAngleRotation_right] at hcoord
  have hcoord' : inner ℝ x (o.rightAngleRotation α₁) =
      inner ℝ x α₀ * inner ℝ α₀ (o.rightAngleRotation α₁) +
        (o.areaForm α₀) x * inner ℝ α₀ α₁ := by
    rw [o.inner_rightAngleRotation_right x α₁,
      o.inner_rightAngleRotation_right α₀ α₁]
    rw [real_inner_comm x α₀] at hcoord
    norm_num at hcoord
    nlinarith [hcoord]
  calc
    |inner ℝ x (o.rightAngleRotation α₁)| =
        |inner ℝ x α₀ * inner ℝ α₀ (o.rightAngleRotation α₁) +
          (o.areaForm α₀) x * inner ℝ α₀ α₁| := by rw [hcoord']
    _ ≤ |inner ℝ x α₀ * inner ℝ α₀ (o.rightAngleRotation α₁)| +
        |(o.areaForm α₀) x * inner ℝ α₀ α₁| := abs_add_le _ _
    _ = |inner ℝ α₀ (o.rightAngleRotation α₁)| * |inner ℝ x α₀| +
        |inner ℝ α₀ α₁| * |inner ℝ x (o.rightAngleRotation α₀)| := by
      rw [abs_mul, abs_mul, ← o.inner_rightAngleRotation_left α₀ x,
        real_inner_comm (o.rightAngleRotation α₀) x]
      ring
end Auto
