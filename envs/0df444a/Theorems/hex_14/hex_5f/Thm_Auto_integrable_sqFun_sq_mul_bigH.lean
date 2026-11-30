-- Prove2me | Theorems.hex_14.hex_5f.Thm_Auto_integrable_sqFun_sq_mul_bigH
-- name    : Auto.integrable_sqFun_sq_mul_bigH
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:42:58.37813+00:00
-- url     : https://prove2.me/theorems/145f9dab-1cd3-5e24-8575-dc47b30273d5
-- title:
--   Auto: integrable sq Fun sq mul big H
-- statement:
--   The Auto construction uses the integrable sq Fun sq mul big H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2623-L2631
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2623-L2631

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

theorem Auto.integrable_sqFun_sq_mul_bigH {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 * bigH f x) μ := by sorry
