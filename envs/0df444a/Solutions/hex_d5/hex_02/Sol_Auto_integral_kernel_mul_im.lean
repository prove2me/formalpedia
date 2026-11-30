-- Prove2me | solution 1 for Auto.integral_kernel_mul_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:12:29.620308+00:00
-- url     : https://prove2.me/submissions/4b06c145-378e-4f08-b931-0dc11ad76fdb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_58.hex_96.Thm_Auto_integral_hilbertKernel_mul_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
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
theorem _root_.solution (N : ℕ) (k : ℤ) (hk : k.natAbs < N) (z : ℂ) :
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * (eZ k θ * z).im)
      = -(k.sign : ℝ) * z.re := by
  have h1 : ∀ θ : ℝ, hilbertKernel N θ * (eZ k θ * z).im
      = (((hilbertKernel N θ : ℝ) : ℂ) * eZ k θ * z).im := by
    intro θ
    rw [mul_assoc, ← Complex.im_ofReal_mul]
  have hcont : Continuous fun θ : ℝ ↦ ((hilbertKernel N θ : ℝ) : ℂ) * eZ k θ * z :=
    (((Complex.continuous_ofReal.comp (continuous_hilbertKernel N)).mul
      (continuous_eZ k)).mul continuous_const)
  have hIm : (∫ θ in (0:ℝ)..1, (((hilbertKernel N θ : ℝ) : ℂ) * eZ k θ * z).im)
      = (∫ θ in (0:ℝ)..1, ((hilbertKernel N θ : ℝ) : ℂ) * eZ k θ * z).im := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact _root_.integral_im (hcont.intervalIntegrable _ _).1
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), hIm,
    intervalIntegral.integral_mul_const, integral_hilbertKernel_mul_eZ N k hk]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  ring
end Auto
