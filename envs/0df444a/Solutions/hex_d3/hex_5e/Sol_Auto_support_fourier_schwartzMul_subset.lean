-- Prove2me | solution 1 for Auto.support_fourier_schwartzMul_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:48:40.73016+00:00
-- url     : https://prove2.me/submissions/ef53d266-12b5-4e28-aad9-0971be7caa65

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_30.hex_92.Thm_Auto_support_fourierInv_schwartzMul_subset
public import Theorems.hex_f9.hex_a7.Thm_Auto_support_fourierInv_eq_neg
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
theorem _root_.solution (a b : 𝓢(V, ℂ)) {S T : Set V}
    (ha : Function.support (fun x : V ↦ (𝓕 a) x) ⊆ S)
    (hb : Function.support (fun x : V ↦ (𝓕 b) x) ⊆ T) :
    Function.support (fun x : V ↦ (𝓕 (schwartzMul a b)) x) ⊆ S + T := by
  have ha' : Function.support (fun x : V ↦ (𝓕⁻ a) x) ⊆ -S := by
    rw [support_fourierInv_eq_neg]
    exact Set.neg_subset_neg.mpr ha
  have hb' : Function.support (fun x : V ↦ (𝓕⁻ b) x) ⊆ -T := by
    rw [support_fourierInv_eq_neg]
    exact Set.neg_subset_neg.mpr hb
  have hmain := support_fourierInv_schwartzMul_subset a b ha' hb'
  rw [support_fourierInv_eq_neg] at hmain
  have hneg : -Function.support (fun x : V ↦ (𝓕 (schwartzMul a b)) x) ⊆ -(S + T) := by
    refine hmain.trans ?_
    exact (neg_add S T).symm.subset
  have := Set.neg_subset_neg.mpr hneg
  simpa using this
end Auto
