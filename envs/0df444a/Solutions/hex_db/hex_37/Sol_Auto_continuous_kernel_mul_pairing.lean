-- Prove2me | solution 1 for Auto.continuous_kernel_mul_pairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:41.513597+00:00
-- url     : https://prove2.me/submissions/f46848e6-b3b9-4f22-b7a4-7f130fbd5a36

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_d1.hex_8e.Thm_Auto_inner_bigH_bigVphase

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
    Continuous fun θ : ℝ ↦ hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ := by
  have h1 : (fun θ : ℝ ↦ hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ)
      = fun θ : ℝ ↦ hilbertKernel N θ * ∑ i : Fin N, ∑ j : Fin N,
          -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ *
              ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im := by
    funext θ
    rw [inner_bigH_bigVphase hf]
  rw [h1]
  exact (continuous_hilbertKernel N).mul
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul
        (Complex.continuous_im.comp ((continuous_eZ _).mul continuous_const)))
end Auto
