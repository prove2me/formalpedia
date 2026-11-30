-- Prove2me | solution 1 for Auto.hilbertKernelL1_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:14:41.972499+00:00
-- url     : https://prove2.me/submissions/a7d175c2-4341-4a95-a0f7-acddd2c38b13

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_41.hex_c9.Thm_Auto_abs_hilbertKernel_le
public import Theorems.hex_78.hex_1d.Thm_Auto_abs_hilbertKernel_le_div_abs_sin
public import Theorems.hex_69.hex_ce.Thm_Auto_intervalIntegrable_abs_hilbertKernel
public import Theorems.hex_56.hex_9e.Thm_Auto_integral_abs_hilbertKernel_symm
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) : hilbertKernelL1 N ≤ 4 * (1 + Real.log N) := by
  rcases lt_or_ge N 2 with hN | hN
  · -- `K` vanishes identically for `N ≤ 1`
    have h0 : ∀ θ : ℝ, hilbertKernel N θ = 0 := by
      intro θ
      have : Finset.Ico 1 N = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hilbertKernel, this]
    have : hilbertKernelL1 N = 0 := by simp [hilbertKernelL1, h0]
    rw [this]
    have : (0:ℝ) ≤ Real.log N := Real.log_natCast_nonneg N
    linarith
  -- `N ≥ 2`
  have hN0 : (0:ℝ) < N := by positivity
  have hNle : (1:ℝ) / N ≤ 1 / 2 := by
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
    exact_mod_cast hN
  have hNpos : (0:ℝ) < 1 / N := by positivity
  -- split `[0,1]` at `1/2` and reflect
  have hsplit1 : hilbertKernelL1 N = 2 * ∫ θ in (0:ℝ)..(1/2 : ℝ), |hilbertKernel N θ| := by
    rw [hilbertKernelL1, ← intervalIntegral.integral_add_adjacent_intervals
      (b := (1/2 : ℝ)) (intervalIntegrable_abs_hilbertKernel N _ _)
      (intervalIntegrable_abs_hilbertKernel N _ _), integral_abs_hilbertKernel_symm]
    ring
  -- split `[0,1/2]` at `1/N`
  have hsplit2 : (∫ θ in (0:ℝ)..(1/2 : ℝ), |hilbertKernel N θ|)
      = (∫ θ in (0:ℝ)..(1/N : ℝ), |hilbertKernel N θ|)
        + ∫ θ in (1/N : ℝ)..(1/2 : ℝ), |hilbertKernel N θ| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_hilbertKernel N _ _)
      (intervalIntegrable_abs_hilbertKernel N _ _)).symm
  -- near the origin use the crude bound `|K| ≤ 2N`
  have hnear : (∫ θ in (0:ℝ)..(1/N : ℝ), |hilbertKernel N θ|) ≤ 2 := by
    have := intervalIntegral.integral_mono_on (f := fun θ ↦ |hilbertKernel N θ|)
      (g := fun _ : ℝ ↦ 2 * (N : ℝ)) hNpos.le
      (intervalIntegrable_abs_hilbertKernel N _ _)
      (_root_.intervalIntegrable_const) (fun θ _ ↦ abs_hilbertKernel_le N θ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine this.trans ?_
    rw [sub_zero, show (1 / (N:ℝ)) * (2 * N) = 2 by field_simp]
  -- away from the origin use `|K(θ)| ≤ 1/θ`
  have hfar : (∫ θ in (1/N : ℝ)..(1/2 : ℝ), |hilbertKernel N θ|) ≤ Real.log N := by
    have hbound : ∀ θ ∈ Set.Icc (1/(N:ℝ)) (1/2 : ℝ), |hilbertKernel N θ| ≤ θ⁻¹ := by
      rintro θ ⟨hθ1, hθ2⟩
      have hθ0 : 0 < θ := lt_of_lt_of_le hNpos hθ1
      have hjordan : 2 * θ ≤ Real.sin (π * θ) := by
        have := Real.mul_le_sin (x := π * θ) (by positivity) (by nlinarith [Real.pi_pos])
        calc 2 * θ = 2 / π * (π * θ) := by field_simp
          _ ≤ Real.sin (π * θ) := this
      have hsinpos : 0 < Real.sin (π * θ) := lt_of_lt_of_le (by positivity) hjordan
      have := abs_hilbertKernel_le_div_abs_sin N hsinpos.ne'
      rw [abs_of_pos hsinpos] at this
      refine this.trans ?_
      have h2 : 2 / Real.sin (π * θ) ≤ 2 / (2 * θ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hjordan
      rw [show (2:ℝ) / (2 * θ) = θ⁻¹ by field_simp] at h2
      exact h2
    have hmono := intervalIntegral.integral_mono_on (f := fun θ ↦ |hilbertKernel N θ|)
      (g := fun θ : ℝ ↦ θ⁻¹) hNle
      (intervalIntegrable_abs_hilbertKernel N _ _)
      ((intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith)
        (by fun_prop))) hbound
    rw [integral_inv_of_pos hNpos (by norm_num)] at hmono
    refine hmono.trans ?_
    have : (1/2 : ℝ) / (1/(N:ℝ)) = (N:ℝ) / 2 := by field_simp
    rw [this]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog : (0:ℝ) ≤ Real.log N := Real.log_natCast_nonneg N
  rw [hsplit1, hsplit2]
  linarith
end Auto
