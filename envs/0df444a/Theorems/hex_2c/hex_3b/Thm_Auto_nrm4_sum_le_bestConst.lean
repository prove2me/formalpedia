-- Prove2me | Theorems.hex_2c.hex_3b.Thm_Auto_nrm4_sum_le_bestConst
-- name    : Auto.nrm4_sum_le_bestConst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:05.235237+00:00
-- url     : https://prove2.me/theorems/2c3b0ea5-a0e1-5392-9e76-607d35c5a459
-- title:
--   Auto: nrm4 sum le best Const
-- statement:
--   The Auto construction uses the nrm4 sum le best Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1361-L1365
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1361-L1365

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

theorem Auto.nrm4_sum_le_bestConst {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ≤ bestConst μ f := by sorry
