-- Prove2me | Theorems.hex_3e.hex_a3.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesHasSumAt_iff_mvPowerSeriesHasSumAt
-- name    : GlobalTheory.ConvSer.Bridge.powerSeriesHasSumAt_iff_mvPowerSeriesHasSumAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:13.580243+00:00
-- url     : https://prove2.me/theorems/3ea3bfcf-2cd7-4bd5-92b7-4cbd679c187b
-- title:
--   Bridge: power Series Has Sum At iff mv Power Series Has Sum At
-- statement:
--   The Bridge construction uses the power Series Has Sum At iff mv Power Series Has Sum At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L31-L38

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

theorem GlobalTheory.ConvSer.Bridge.powerSeriesHasSumAt_iff_mvPowerSeriesHasSumAt (f : PowerSeries K) (t a : K) : PowerSeriesHasSumAt f t a ↔ HS f (fun _ : Unit => t) a := by sorry
