-- Prove2me | solution 2 for Auto.support_fourierInv_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:46:07.206541+00:00
-- url     : https://prove2.me/submissions/b776b0d1-277f-4068-8e3b-8e1c8002cd05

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
