-- Prove2me | Theorems.hex_1a.hex_e0.Thm_Auto_I_mul_im
-- name    : Auto.I_mul_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:14:29.257711+00:00
-- url     : https://prove2.me/theorems/1ae0e528-ec67-54fc-87d8-cb3622238b20
-- title:
--   Auto: I mul im
-- statement:
--   The Auto construction uses the I mul im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2902-L2905
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2902-L2905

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

theorem Auto.I_mul_im (z : ℂ) : Complex.I * ((z.im : ℝ) : ℂ) = (z - conj z) / 2 := by sorry
