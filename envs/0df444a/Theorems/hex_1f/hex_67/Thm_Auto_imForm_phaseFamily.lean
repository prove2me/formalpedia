-- Prove2me | Theorems.hex_1f.hex_67.Thm_Auto_imForm_phaseFamily
-- name    : Auto.imForm_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:17.090988+00:00
-- url     : https://prove2.me/theorems/1f67455c-6444-4176-a7a9-ef9f1fe945bd
-- title:
--   Auto: im Form phase Family
-- statement:
--   The Auto construction uses the im Form phase Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1871-L1877
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1871-L1877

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

theorem Auto.imForm_phaseFamily {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (i j : Fin N) (x : α) :
    imForm (phaseFamily f θ) i j x
      = (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im := by sorry
