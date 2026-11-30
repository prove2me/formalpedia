-- Prove2me | solution 1 for Auto.integral_sq_psi_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:08:08.755178+00:00
-- url     : https://prove2.me/submissions/344ca028-a0c0-4d9c-87d4-aea4f328126c

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_b2.hex_d5.Thm_Auto_eta_nonneg
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_8e.hex_e8.Thm_Auto_psi_eq_sub
public import Theorems.hex_07.hex_1e.Thm_Auto_psi_nonneg
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self


section
set_option autoImplicit true
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
private lemma psi_le_one (x : ℝ) : psi x ≤ 1 := by
  by_cases hx : 0 < x
  · rw [psi_eq_sub hx]
    have := Real.smoothTransition.le_one (4 - x ^ 2)
    have := eta_nonneg (2 * x)
    dsimp [eta] at *
    linarith
  · rw [psi_eq_zero_of_lt_half (by linarith)]
    norm_num
open FourierTransform SchwartzMap LineDeriv
end Auto
end
end

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution : (∫ x : ℝ, psi x ^ 2) ≤ 3 / 2 := by
  have hc : Continuous psi := (contDiff_psi (n := 1)).continuous
  have hz : psi (1 / 2) = 0 := by
    rw [psi_eq_sub (by norm_num), eta_eq_one (by norm_num), eta_eq_one (by norm_num)]
    ring
  have he : (∫ x : ℝ, psi x ^ 2) = ∫ x in (1 / 2 : ℝ)..2, psi x ^ 2 := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hxs : x ∈ Set.Icc (1 / 2 : ℝ) 2 := support_psi_subset (by
      intro h; exact hx (by simp [h]))
    refine ⟨lt_of_le_of_ne hxs.1 ?_, hxs.2⟩
    intro h
    subst x
    exact hx (by change psi (1 / 2) ^ 2 = 0; rw [hz]; norm_num)
  rw [he]
  calc (∫ x in (1 / 2 : ℝ)..2, psi x ^ 2) ≤ ∫ x in (1 / 2 : ℝ)..2, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((show Continuous (fun x ↦ psi x ^ 2) from hc.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro x _
        nlinarith [psi_nonneg x, psi_le_one x]
    _ = 3 / 2 := by norm_num
end Auto
