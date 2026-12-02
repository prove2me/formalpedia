-- Prove2me | Theorems.hex_2c.hex_ec.Thm_GlobalTheory_SW_Repro_setIntegral_comp_of_stable
-- name    : GlobalTheory.SW.Repro.setIntegral_comp_of_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:13:02.002298+00:00
-- url     : https://prove2.me/theorems/2cecd365-6008-57e1-b690-7029fd61b188
-- title:
--   Repro: set Integral comp of stable
-- statement:
--   The Repro construction uses the set Integral comp of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L16-L22

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_72.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlabStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighestStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Repro

theorem GlobalTheory.SW.Repro.setIntegral_comp_of_stable {V : Type} [MeasurableSpace V] {ν : Measure V} {S : Set V}
    (hS : MeasurableSet S) {u : V → V} (hu : MeasurePreserving u ν ν) (hSu : ∀ x, u x ∈ S ↔ x ∈ S)
    {f : V → ℂ} (hf : AEStronglyMeasurable f (ν.restrict S)) :
    ∫ x in S, f (u x) ∂ν = ∫ x in S, f x ∂ν := by sorry
