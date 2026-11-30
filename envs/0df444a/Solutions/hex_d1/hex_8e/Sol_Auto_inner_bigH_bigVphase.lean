-- Prove2me | solution 1 for Auto.inner_bigH_bigVphase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:57:51.907283+00:00
-- url     : https://prove2.me/submissions/5feb3358-1a4d-4658-8666-77230022d603

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_a9.Thm_Auto_integrable_bigH_mul
public import Theorems.hex_3e.hex_67.Thm_Auto_integral_im_const_mul
public import Theorems.hex_38.hex_f2.Thm_Auto_bigH_mul_bigVphase_eq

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
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    (∫ x, bigH f x * bigVphase f θ x ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im := by
  have hterm : ∀ i j : Fin N, Integrable (fun x ↦ -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
      (eZ ((i : ℤ) - (j : ℤ)) θ *
        (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im) μ :=
    fun i j ↦ ((((integrable_bigH_mul hf i j).const_mul
      (eZ ((i : ℤ) - (j : ℤ)) θ))).im).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ bigH_mul_bigVphase_eq f θ x),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    integral_im_const_mul (integrable_bigH_mul hf i j)]
end Auto
