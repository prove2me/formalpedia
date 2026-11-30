-- Prove2me | Theorems.hex_3f.hex_71.Thm_Auto_integrable_pairingSum
-- name    : Auto.integrable_pairingSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:28:17.104441+00:00
-- url     : https://prove2.me/theorems/3f717ea4-3cc1-5873-8405-04e96b37f1e9
-- title:
--   Auto: integrable pairing Sum
-- statement:
--   The Auto construction uses the integrable pairing Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L964-L968
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L964-L968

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

theorem Auto.integrable_pairingSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ pairingSum f i j k l x) μ := by sorry
