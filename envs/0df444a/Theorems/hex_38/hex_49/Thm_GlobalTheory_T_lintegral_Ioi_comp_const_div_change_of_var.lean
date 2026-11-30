-- Prove2me | Theorems.hex_38.hex_49.Thm_GlobalTheory_T_lintegral_Ioi_comp_const_div_change_of_var
-- name    : GlobalTheory.T.lintegral_Ioi_comp_const_div_change_of_var
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:43:12.218019+00:00
-- url     : https://prove2.me/theorems/38491968-e1de-5d9c-9c36-4f1ad8a6d57e
-- title:
--   T: lintegral Ioi comp const div change of var
-- statement:
--   The T construction uses the lintegral Ioi comp const div change of var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralIoiCompConstDivChangeOfVarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralIoiCompConstDivChangeOfVarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVar
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_41.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_Ioi_comp_const_div_change_of_var : ∀ (κ : ℝ), 0 < κ → ∀ w : ℝ → ENNReal, Measurable w → ∫⁻ t in Set.Ioi (0 : ℝ), w (κ / t) * ENNReal.ofReal t / ENNReal.ofReal t = ENNReal.ofReal κ * ∫⁻ t in Set.Ioi (0 : ℝ), w t / ENNReal.ofReal (t ^ 2) := by sorry
