-- Prove2me | Theorems.hex_02.hex_b5.Thm_GlobalTheory_T_unipotentColumnWhittakerTransform_column_law
-- name    : GlobalTheory.T.unipotentColumnWhittakerTransform_column_law
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:52:02.22113+00:00
-- url     : https://prove2.me/theorems/02b55949-fcea-503e-a9ed-30a812e6c8b2
-- title:
--   T: unipotent Column Whittaker Transform column law
-- statement:
--   The T construction uses the unipotent Column Whittaker Transform column law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentColumnWhittakerTransformColumnLawStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentColumnWhittakerTransformColumnLawStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformColumnLaw
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_01.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformColumnLawStatement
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

theorem GlobalTheory.T.unipotentColumnWhittakerTransform_column_law : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ) (f : GA E a → ℂ), Good ψ (m + 1) f → ∀ (y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → Ad E) (g : GA E a), colT ψ (m + 1) f (blkU y * g) = ψ (dot (eLast a (m + 1)) y) * colT ψ (m + 1) f g := by sorry
