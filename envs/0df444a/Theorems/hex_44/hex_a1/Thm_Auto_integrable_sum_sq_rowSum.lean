-- Prove2me | Theorems.hex_44.hex_a1.Thm_Auto_integrable_sum_sq_rowSum
-- name    : Auto.integrable_sum_sq_rowSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:04:43.697531+00:00
-- url     : https://prove2.me/theorems/44a1c719-c364-5077-a94e-b3b001b052dc
-- title:
--   Auto: integrable sum sq row Sum
-- statement:
--   The Auto construction uses the integrable sum sq row Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1025-L1030
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1025-L1030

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

theorem Auto.integrable_sum_sq_rowSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ ∑ i, rowSum f i x ^ 2) μ := by sorry
