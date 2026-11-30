-- Prove2me | Theorems.hex_18.hex_b7.Thm_Auto_sqFun_sq_mul_eq
-- name    : Auto.sqFun_sq_mul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:10.996129+00:00
-- url     : https://prove2.me/theorems/18b7c80a-ee31-5c31-ad4f-1dde21938bef
-- title:
--   Auto: sq Fun sq mul eq
-- statement:
--   `S(x)^2 f_n(x) \overline{f_{n'}(x)}` written as a sum of quadruple products.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1488-L1497
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1488-L1497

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

theorem Auto.sqFun_sq_mul_eq {N : ℕ} (f : Fin N → α → ℂ) (n n' : Fin N) (x : α) :
    ((sqFun f x ^ 2 : ℝ) : ℂ) * (f n x * conj (f n' x))
      = ∑ m, f m x * f n x * conj (f m x * f n' x) := by sorry
