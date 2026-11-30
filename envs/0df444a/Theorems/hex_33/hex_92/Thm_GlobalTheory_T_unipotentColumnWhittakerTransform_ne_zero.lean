-- Prove2me | Theorems.hex_33.hex_92.Thm_GlobalTheory_T_unipotentColumnWhittakerTransform_ne_zero
-- name    : GlobalTheory.T.unipotentColumnWhittakerTransform_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:46.969854+00:00
-- url     : https://prove2.me/theorems/339257d4-0b81-5a8d-ad39-bc33191a26a2
-- title:
--   T: unipotent Column Whittaker Transform ne zero
-- statement:
--   The T construction uses the unipotent Column Whittaker Transform ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentColumnWhittakerTransformNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentColumnWhittakerTransformNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZero
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotentColumnWhittakerTransform_ne_zero : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ) (f : GA E a → ℂ), m + 1 < a → Good ψ (m + 1) f → f ≠ 0 → colT ψ (m + 1) f ≠ 0 := by sorry
