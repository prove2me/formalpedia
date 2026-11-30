-- Prove2me | solution 1 for LinearMap.sin_angle_eq_norm_orthogonal_starProjection_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:33.78781+00:00
-- url     : https://prove2.me/submissions/de523835-e764-4670-a55e-75609819718a

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace LinearMap
theorem _root_.solution
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.sin (InnerProductGeometry.angle x y) =
      ‖((ℝ ∙ y)ᗮ.starProjection x : V)‖ := by
  let K : Submodule ℝ V := ℝ ∙ y
  have hx0 : x ≠ 0 := by
    intro h
    have hxnorm : ‖x‖ = 0 := by simp [h]
    linarith
  have hy0 : y ≠ 0 := by
    intro h
    have hynorm : ‖y‖ = 0 := by simp [h]
    linarith
  have hproj : K.starProjection x = (inner ℝ y x) • y := by
    simpa [K] using
      (Submodule.starProjection_unit_singleton (𝕜 := ℝ) (v := y) hy x)
  have hproj_sq : ‖K.starProjection x‖ ^ 2 = (inner ℝ x y) * (inner ℝ x y) := by
    rw [hproj, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm]
    ring
  have hpyth := K.norm_sq_eq_add_norm_sq_starProjection x
  have hcomp_sq :
      ‖Kᗮ.starProjection x‖ ^ 2 = 1 - (inner ℝ x y) * (inner ℝ x y) := by
    rw [hx] at hpyth
    nlinarith
  have hinnerx : inner ℝ x x = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, hx]
    norm_num
  have hinnery : inner ℝ y y = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, hy]
    norm_num
  rw [InnerProductGeometry.sin_angle hx0 hy0]
  rw [hinnerx, hinnery, one_mul, hx, hy, mul_one, div_one]
  rw [← hcomp_sq, Real.sqrt_sq (norm_nonneg _)]
end LinearMap
