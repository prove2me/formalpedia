-- Prove2me | Theorems.hex_1b.hex_45.Thm_GlobalTheory_MomOne_TaylorRead_eventuallyEq_of_tay_eq
-- name    : GlobalTheory.MomOne.TaylorRead.eventuallyEq_of_tay_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:37:39.013568+00:00
-- url     : https://prove2.me/theorems/1b45cd6c-001e-4a55-bc32-7f64c529b9de
-- title:
--   Taylor Read: eventually Eq of tay eq
-- statement:
--   The Taylor Read construction uses the eventually Eq of tay eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesInChartRingHomLaws.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesInChartRingHomLaws.lean#L42-L58

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead

theorem GlobalTheory.MomOne.TaylorRead.eventuallyEq_of_tay_eq {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (h : tay F = tay G) : F =ᶠ[𝓝 0] G := by sorry
