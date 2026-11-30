-- Prove2me | Theorems.hex_0a.hex_f7.Thm_GlobalTheory_ConvSer_Bridge_csub_eq_subst
-- name    : GlobalTheory.ConvSer.Bridge.csub_eq_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:29.929084+00:00
-- url     : https://prove2.me/theorems/0af75f5a-adc3-511e-88ef-4af108ae22b4
-- title:
--   Bridge: csub eq subst
-- statement:
--   The Bridge construction uses the csub eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L90-L99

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

theorem GlobalTheory.ConvSer.Bridge.csub_eq_subst {σ τ : Type} [Fintype σ] (a : σ → MvPowerSeries τ K)
    (S : MvPowerSeries σ K) (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) :
    csub a S = MvPowerSeries.subst a S := by sorry
