-- Prove2me | solution 1 for Auto.aux_measurePreserving_WOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:07.912128+00:00
-- url     : https://prove2.me/submissions/6303c8b1-65f8-4881-ac68-72f6e66425fa

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_4c.hex_33.Thm_Auto_aux_measurePreserving_balancedScale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution :
    MeasurePreserving (aux_WOneContinuousLinearEquiv : RealPlane → RealPlane) volume volume := by
  have hshear₁ : MeasurePreserving (fun v : RealPlane => (v.1 + v.2, v.2)) volume volume := by
    change MeasurePreserving (fun v : RealPlane => (v.1 + v.2, v.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
    exact measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
  have hscale := aux_measurePreserving_balancedScale (a := Real.sqrt 2) (by positivity)
  have hshear₂ : MeasurePreserving (fun v : RealPlane => (v.1, v.2 - v.1)) volume volume := by
    change MeasurePreserving (fun v : RealPlane => (v.1, v.2 - v.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
    exact measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)
  have hcomp := hshear₂.comp (hscale.comp hshear₁)
  convert hcomp using 1
  funext v
  rcases v with ⟨x, y⟩
  ext <;> dsimp [Function.comp_apply, aux_balancedScale,
    aux_WOneContinuousLinearEquiv]
  · simp [div_eq_mul_inv, mul_comm]
  · have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    field_simp
    rw [hsq]
    ring
end Auto
