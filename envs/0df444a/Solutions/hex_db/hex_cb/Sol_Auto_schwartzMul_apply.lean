-- Prove2me | solution 1 for Auto.schwartzMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:32:06.897922+00:00
-- url     : https://prove2.me/submissions/797a6e79-1509-4c4c-9d46-b07388bd6113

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
namespace Auto
theorem _root_.solution (a b : 𝓢(V, ℂ)) (x : V) :
    schwartzMul a b x = a x * b x := rfl
end Auto
