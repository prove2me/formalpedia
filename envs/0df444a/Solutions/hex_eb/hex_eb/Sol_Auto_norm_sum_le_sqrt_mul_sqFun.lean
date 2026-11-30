-- Prove2me | solution 1 for Auto.norm_sum_le_sqrt_mul_sqFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:14.001658+00:00
-- url     : https://prove2.me/submissions/aee4ebf0-393a-48e3-8866-fba643e6a221

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (x : α) :
    ‖∑ n, c n * f n x‖ ≤ Real.sqrt N * sqFun f x := by
  have h1 : ‖∑ n, c n * f n x‖ ≤ ∑ n, ‖f n x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc n)
  refine h1.trans ?_
  have h2 : (∑ n, ‖f n x‖) ^ 2 ≤ (N : ℝ) * ∑ n, ‖f n x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun n ↦ ‖f n x‖)
    simpa using this
  have h3 : ((N : ℝ) * ∑ n, ‖f n x‖ ^ 2) = (Real.sqrt N * sqFun f x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_sqFun]
  rw [h3] at h2
  have hnn : (0:ℝ) ≤ Real.sqrt N * sqFun f x :=
    mul_nonneg (Real.sqrt_nonneg _) (sqFun_nonneg f x)
  have hsum : (0:ℝ) ≤ ∑ n, ‖f n x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith [h2, hnn, hsum]
end Auto
