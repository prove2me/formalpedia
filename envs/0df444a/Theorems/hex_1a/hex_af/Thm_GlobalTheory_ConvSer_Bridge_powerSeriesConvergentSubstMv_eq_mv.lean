-- Prove2me | Theorems.hex_1a.hex_af.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesConvergentSubstMv_eq_mv
-- name    : GlobalTheory.ConvSer.Bridge.powerSeriesConvergentSubstMv_eq_mv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:33.427111+00:00
-- url     : https://prove2.me/theorems/1aafbc97-1cbb-45c4-b295-9f4fe123b768
-- title:
--   Bridge: power Series Convergent Subst Mv eq mv
-- statement:
--   The Bridge construction uses the power Series Convergent Subst Mv eq mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L16-L23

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

theorem GlobalTheory.ConvSer.Bridge.powerSeriesConvergentSubstMv_eq_mv {τ : Type} (s : MvPowerSeries τ K) (f : PowerSeries K) :
    csub1 s f = csub (fun _ : Unit => s) f := by sorry
