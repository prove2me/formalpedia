-- Prove2me | Theorems.hex_1a.hex_70.Thm_Auto_sqFun_sq_mul_re_eq
-- name    : Auto.sqFun_sq_mul_re_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:38.582426+00:00
-- url     : https://prove2.me/theorems/1a70e3c2-32cf-5663-8fdc-dbc6ac868af9
-- title:
--   Auto: sq Fun sq mul re eq
-- statement:
--   The Auto construction uses the sq Fun sq mul re eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1563-L1568
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1563-L1568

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
omit [MeasurableSpace α]

theorem Auto.sqFun_sq_mul_re_eq {N : ℕ} (f : Fin N → α → ℂ) (w : ℂ) (n n' : Fin N) (x : α) :
    sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re
      = (w * ∑ m, f m x * f n x * conj (f m x * f n' x)).re := by sorry
