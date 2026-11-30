-- Prove2me | Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul
-- name    : UpperTheory.Esk.coe_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:55:54.897121+00:00
-- url     : https://prove2.me/theorems/05b50f00-da31-505d-a2e4-4dba5ba9bd99
-- title:
--   Esk: coe smul
-- statement:
--   The Esk construction uses the coe smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ComplexMinusRealLineMeasureCoordinates.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ComplexMinusRealLineMeasureCoordinates.lean#L70-L70

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk

theorem UpperTheory.Esk.coe_smul (g : GL (Fin 2) ℝ) (z : P) : (g • z).1 = num g z.1 / den g z.1 := by sorry
