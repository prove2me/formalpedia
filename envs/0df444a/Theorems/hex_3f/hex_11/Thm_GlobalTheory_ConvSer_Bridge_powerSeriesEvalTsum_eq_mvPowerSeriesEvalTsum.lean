-- Prove2me | Theorems.hex_3f.hex_11.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesEvalTsum_eq_mvPowerSeriesEvalTsum
-- name    : GlobalTheory.ConvSer.Bridge.powerSeriesEvalTsum_eq_mvPowerSeriesEvalTsum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:57.899865+00:00
-- url     : https://prove2.me/theorems/3f11a0db-09fe-4bc0-9022-dcc2a910c110
-- title:
--   Bridge: power Series Eval Tsum eq mv Power Series Eval Tsum
-- statement:
--   The Bridge construction uses the power Series Eval Tsum eq mv Power Series Eval Tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L25-L29

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConvergentSubstOneVariableAndFormalAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.Bridge
variable {K : Type} [NormedField K]

theorem GlobalTheory.ConvSer.Bridge.powerSeriesEvalTsum_eq_mvPowerSeriesEvalTsum (f : PowerSeries K) (t : K) : ev1 f t = ev f (fun _ : Unit => t) := by sorry
