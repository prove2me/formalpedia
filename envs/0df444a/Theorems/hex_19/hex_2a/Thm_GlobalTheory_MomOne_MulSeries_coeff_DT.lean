-- Prove2me | Theorems.hex_19.hex_2a.Thm_GlobalTheory_MomOne_MulSeries_coeff_DT
-- name    : GlobalTheory.MomOne.MulSeries.coeff_DT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:36:16.893103+00:00
-- url     : https://prove2.me/theorems/192a0a67-a0d0-55df-b98b-b6cb6e8509a6
-- title:
--   Mul Series: coeff DT
-- statement:
--   The Mul Series construction uses the coeff DT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L20-L25

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.MulSeries.coeff_DT (f : ℂ_[q]⟦X⟧) (n : ℕ) :
    coeff n (DT f) = coeff (n + 1) f * (n + 1) + coeff n f * n := by sorry
