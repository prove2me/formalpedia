-- Prove2me | Theorems.hex_1e.hex_20.Thm_Auto_nrmS_phaseChange
-- name    : Auto.nrmS_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:12.212577+00:00
-- url     : https://prove2.me/theorems/1e20a5db-043d-56cc-9bc6-cdbe50336f74
-- title:
--   Auto: nrm S phase Change
-- statement:
--   The Auto construction uses the nrm S phase Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2570-L2576
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2570-L2576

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

theorem Auto.nrmS_phaseChange {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) : nrmS μ (phaseChange f c) = nrmS μ f := by sorry
