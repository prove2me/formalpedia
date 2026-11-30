-- Prove2me | Theorems.hex_1c.hex_77.Thm_GlobalTheory_T_flagUnipotentLebesgueMeasure_isHaarOn
-- name    : GlobalTheory.T.flagUnipotentLebesgueMeasure_isHaarOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:46:59.491134+00:00
-- url     : https://prove2.me/theorems/1c7731e8-3ffb-47ac-815a-d281febeb9e2
-- title:
--   T: flag Unipotent Lebesgue Measure is Haar On
-- statement:
--   The T construction uses the flag Unipotent Lebesgue Measure is Haar On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOnStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOnStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagUnipotentLebesgueMeasure_isHaarOn : ∀ k r : ℕ, IsHaarOn (Nset k r) (lebN k r) := by sorry
