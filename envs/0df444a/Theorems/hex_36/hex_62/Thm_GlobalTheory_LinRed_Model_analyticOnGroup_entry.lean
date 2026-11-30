-- Prove2me | Theorems.hex_36.hex_62.Thm_GlobalTheory_LinRed_Model_analyticOnGroup_entry
-- name    : GlobalTheory.LinRed.Model.analyticOnGroup_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:18.616466+00:00
-- url     : https://prove2.me/theorems/3662e6b7-b8c5-58ce-a7e1-11c7f2a55ce6
-- title:
--   Model: analytic On Group entry
-- statement:
--   The Model construction uses the analytic On Group entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L73-L77

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.LinRed.Model.analyticOnGroup_entry (G : Set (Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    AnalyticOnGroup G fun g => g i j := by sorry
