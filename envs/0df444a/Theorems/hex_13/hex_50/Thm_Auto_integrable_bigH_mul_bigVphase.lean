-- Prove2me | Theorems.hex_13.hex_50.Thm_Auto_integrable_bigH_mul_bigVphase
-- name    : Auto.integrable_bigH_mul_bigVphase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:55:01.05013+00:00
-- url     : https://prove2.me/theorems/13502486-d894-5099-bc22-b2f4c98fbbbb
-- title:
--   Auto: integrable big H mul big Vphase
-- statement:
--   The Auto construction uses the integrable big H mul big Vphase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2204-L2209
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2204-L2209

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

theorem Auto.integrable_bigH_mul_bigVphase {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    Integrable (fun x ↦ bigH f x * bigVphase f θ x) μ := by sorry
