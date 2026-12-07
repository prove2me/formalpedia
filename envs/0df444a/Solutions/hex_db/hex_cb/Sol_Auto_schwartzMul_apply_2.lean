-- Prove2me | solution 2 for Auto.schwartzMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:30:16.401896+00:00
-- url     : https://prove2.me/submissions/ef343f18-5f84-406e-afff-d7b151de817c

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
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem solution (a b : 𝓢(V, ℂ)) (x : V) :
    schwartzMul a b x = a x * b x := by 
  rfl
