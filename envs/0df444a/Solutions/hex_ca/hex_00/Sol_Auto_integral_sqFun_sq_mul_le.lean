-- Prove2me | solution 1 for Auto.integral_sqFun_sq_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:27:34.492733+00:00
-- url     : https://prove2.me/submissions/4e9d4dbc-119a-4b69-a4e2-621c3f2e7aa7

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_9c.hex_69.Thm_Auto_nrm4_pow_four
public import Theorems.hex_7d.hex_98.Thm_Auto_nrmS_pow_four
public import Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
public import Theorems.hex_1a.hex_2d.Thm_Auto_sq_integral_mul_le
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (hg : MemLp g 4 μ) :
    (∫ x, sqFun f x ^ 2 * ‖g x‖ ^ 2 ∂μ) ≤ nrmS μ f ^ 2 * nrm4 μ g ^ 2 := by
  have hS := memLp_sqFun hf
  have hFm : MemLp (fun x ↦ sqFun f x ^ 2) 2 μ := by
    have h : MemLp (fun x ↦ sqFun f x * sqFun f x) 2 μ := hS.mul hS
    simpa [sq] using h
  have hGm : MemLp (fun x ↦ ‖g x‖ ^ 2) 2 μ := by
    have h : MemLp (fun x ↦ ‖g x‖ * ‖g x‖) 2 μ := (hg.norm).mul (hg.norm)
    simpa [sq] using h
  have hF : Integrable (fun x ↦ (sqFun f x ^ 2) ^ 2) μ := by
    have h := hFm.integrable_norm_pow (p := 2) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only []
    rw [Real.norm_of_nonneg (by positivity)]
  have hG : Integrable (fun x ↦ (‖g x‖ ^ 2) ^ 2) μ := by
    have h := hGm.integrable_norm_pow (p := 2) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only []
    rw [Real.norm_of_nonneg (by positivity)]
  have hFG : Integrable (fun x ↦ sqFun f x ^ 2 * ‖g x‖ ^ 2) μ := hFm.integrable_mul hGm
  have hCS := sq_integral_mul_le hF hG hFG
  have hFsq : (∫ x, (sqFun f x ^ 2) ^ 2 ∂μ) = pow4S μ f := by
    rw [pow4S]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hGsq : (∫ x, (‖g x‖ ^ 2) ^ 2 ∂μ) = pow4 μ g := by
    rw [pow4]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hFsq, hGsq, ← nrmS_pow_four, ← nrm4_pow_four] at hCS
  have hnn : 0 ≤ ∫ x, sqFun f x ^ 2 * ‖g x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ by positivity
  have hrhs : (0:ℝ) ≤ nrmS μ f ^ 2 * nrm4 μ g ^ 2 := by positivity
  have hsq : (∫ x, sqFun f x ^ 2 * ‖g x‖ ^ 2 ∂μ) ^ 2
      ≤ (nrmS μ f ^ 2 * nrm4 μ g ^ 2) ^ 2 := by
    calc (∫ x, sqFun f x ^ 2 * ‖g x‖ ^ 2 ∂μ) ^ 2
        ≤ nrmS μ f ^ 4 * nrm4 μ g ^ 4 := hCS
      _ = (nrmS μ f ^ 2 * nrm4 μ g ^ 2) ^ 2 := by ring
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hrhs] at h
end Auto
