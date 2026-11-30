-- Prove2me | solution 1 for Auto.continuous_kernel_mul_spaceIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:04.874856+00:00
-- url     : https://prove2.me/submissions/92c0fdc5-7ab7-4ea7-95b3-7ca0e3eef0ac

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_58.hex_c7.Thm_Auto_integral_sqFun_sq_normSq_phaseSum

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
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Continuous fun θ : ℝ ↦ |hilbertKernel N θ| *
      ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ := by
  have h1 : (fun θ : ℝ ↦ |hilbertKernel N θ| *
      ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
      = fun θ : ℝ ↦ |hilbertKernel N θ| * ∑ n : Fin N, ∑ n' : Fin N,
          (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re := by
    funext θ
    rw [integral_sqFun_sq_normSq_phaseSum hf]
  rw [h1]
  exact ((continuous_hilbertKernel N).abs).mul
    (continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun n' _ ↦
      Complex.continuous_re.comp ((continuous_eZ _).mul continuous_const))
end Auto
