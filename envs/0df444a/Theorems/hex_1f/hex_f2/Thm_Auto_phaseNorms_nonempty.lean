-- Prove2me | Theorems.hex_1f.hex_f2.Thm_Auto_phaseNorms_nonempty
-- name    : Auto.phaseNorms_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:35:57.093998+00:00
-- url     : https://prove2.me/theorems/1ff2a08e-d714-5613-b9e4-205b41505662
-- title:
--   Auto: phase Norms nonempty
-- statement:
--   The Auto construction uses the phase Norms nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1336-L1338
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1336-L1338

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

theorem Auto.phaseNorms_nonempty {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) :
    (phaseNorms μ f).Nonempty := by sorry
