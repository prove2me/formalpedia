-- Prove2me | solution 3 for Auto.support_fourierInv_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:21:59.339555+00:00
-- url     : https://prove2.me/submissions/5e64f97d-5e45-4c1b-a592-28a52ec2b388

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem solution (a : 𝓢(V, ℂ)) :
    Function.support (fun x : V ↦ (𝓕⁻ a) x)
      = -Function.support (fun x : V ↦ (𝓕 a) x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
