-- Prove2me | Theorems.hex_3e.hex_67.Thm_Auto_integral_im_const_mul
-- name    : Auto.integral_im_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:50.170153+00:00
-- url     : https://prove2.me/theorems/3e677c1f-e0fb-5119-8fce-ae7c38745938
-- title:
--   Auto: integral im const mul
-- statement:
--   Pulling a constant through the `x`-integral of an imaginary part.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2095-L2098
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2095-L2098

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

theorem Auto.integral_im_const_mul {μ : Measure α} {h : α → ℂ} (hint : Integrable h μ) (w : ℂ) :
    (∫ x, (w * h x).im ∂μ) = (w * ∫ x, h x ∂μ).im := by sorry
