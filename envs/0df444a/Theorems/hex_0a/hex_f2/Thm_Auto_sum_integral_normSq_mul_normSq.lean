-- Prove2me | Theorems.hex_0a.hex_f2.Thm_Auto_sum_integral_normSq_mul_normSq
-- name    : Auto.sum_integral_normSq_mul_normSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:50.099564+00:00
-- url     : https://prove2.me/theorems/0af21bce-3c7f-42aa-ad31-1a2521114f78
-- title:
--   Auto: sum integral norm Sq mul norm Sq
-- statement:
--   The Auto construction uses the sum integral norm Sq mul norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2816-L2830
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2816-L2830

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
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

theorem Auto.sum_integral_normSq_mul_normSq {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∑ m : Fin N, ∑ j : Fin N, ∫ x, ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ) = pow4S μ f := by sorry
