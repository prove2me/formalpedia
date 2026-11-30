-- Prove2me | Theorems.hex_1f.hex_17.Thm_GlobalTheory_MomOneAmice_momInt_of_bd_hat
-- name    : GlobalTheory.MomOneAmice.momInt_of_bd_hat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:22:19.067242+00:00
-- url     : https://prove2.me/theorems/1f176982-0f7a-5f7d-aeca-1eb476c0ecad
-- title:
--   Mom One Amice: mom Int of bd hat
-- statement:
--   The Mom One Amice construction uses the mom Int of bd hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsOfChartCoeffBound.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsOfChartCoeffBound.lean#L11-L47

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJets
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_45.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsOfChartCoeffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomOneAmice

theorem GlobalTheory.MomOneAmice.momInt_of_bd_hat (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (ω : ℂ_[q]) (G : ℂ → ℂ)
    (hG : Differentiable ℂ G) (hB : Bd 1 (hat ι (C ω * logS) G)) :
    MomInt ι (fun _ : Unit => ι.symm ω) G := by sorry
