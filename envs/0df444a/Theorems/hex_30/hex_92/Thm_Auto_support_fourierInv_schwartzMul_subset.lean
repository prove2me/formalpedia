-- Prove2me | Theorems.hex_30.hex_92.Thm_Auto_support_fourierInv_schwartzMul_subset
-- name    : Auto.support_fourierInv_schwartzMul_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:32:24.687209+00:00
-- url     : https://prove2.me/theorems/30925ffb-a831-52f3-8c12-4c135c32ce81
-- title:
--   Auto: support fourier Inv schwartz Mul subset
-- statement:
--   The support of the inverse transform of a product lies in the Minkowski sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L447-L459
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L447-L459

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

theorem Auto.support_fourierInv_schwartzMul_subset (a b : 𝓢(V, ℂ)) {S T : Set V}
    (ha : Function.support (fun x : V ↦ (𝓕⁻ a) x) ⊆ S)
    (hb : Function.support (fun x : V ↦ (𝓕⁻ b) x) ⊆ T) :
    Function.support (fun x : V ↦ (𝓕⁻ (schwartzMul a b)) x) ⊆ S + T := by sorry
