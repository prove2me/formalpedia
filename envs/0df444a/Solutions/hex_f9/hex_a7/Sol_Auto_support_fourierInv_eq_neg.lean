-- Prove2me | solution 1 for Auto.support_fourierInv_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:37:25.92745+00:00
-- url     : https://prove2.me/submissions/66e20952-2049-445a-82bd-e1f954210d81

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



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
namespace Auto
theorem _root_.solution (a : 𝓢(V, ℂ)) :
    Function.support (fun x : V ↦ (𝓕⁻ a) x)
      = -Function.support (fun x : V ↦ (𝓕 a) x) := by
  ext x
  simp only [Set.mem_neg, Function.mem_support, ne_eq]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  rfl
end Auto
