-- Prove2me | solution 1 for Auto.page9_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:06:09.899254+00:00
-- url     : https://prove2.me/submissions/cc7807a3-bc65-4835-87a6-b724d53d6e0d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_a9.Thm_Auto_integrable_bigH_mul
public import Theorems.hex_15.hex_28.Thm_Auto_sq_bigH_eq
public import Theorems.hex_71.hex_7a.Thm_Auto_integrable_sq_bigH_term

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
    (∫ x, bigH f x ^ 2 ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
          (∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).re := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sq_bigH_eq f x),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_sq_bigH_term hf i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ integrable_sq_bigH_term hf i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    show (∫ x, (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))).re ∂μ)
        = (∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).re from
      _root_.integral_re (integrable_bigH_mul hf i j)]
end Auto
