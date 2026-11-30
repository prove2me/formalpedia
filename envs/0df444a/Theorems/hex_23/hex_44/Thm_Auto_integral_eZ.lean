-- Prove2me | Theorems.hex_23.hex_44.Thm_Auto_integral_eZ
-- name    : Auto.integral_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:17:47.734129+00:00
-- url     : https://prove2.me/theorems/234433aa-6764-5817-afb9-aca7014c6afe
-- title:
--   Auto: integral e Z
-- statement:
--   Orthogonality of the characters `e(kθ)` on `[0,1]`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L67-L84
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L67-L84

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

theorem Auto.integral_eZ (k : ℤ) :
    (∫ θ in (0:ℝ)..1, eZ k θ) = if k = 0 then 1 else 0 := by sorry
