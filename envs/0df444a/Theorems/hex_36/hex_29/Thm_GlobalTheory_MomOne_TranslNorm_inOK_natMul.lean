-- Prove2me | Theorems.hex_36.hex_29.Thm_GlobalTheory_MomOne_TranslNorm_inOK_natMul
-- name    : GlobalTheory.MomOne.TranslNorm.inOK_natMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:12:52.675182+00:00
-- url     : https://prove2.me/theorems/36295c93-dca0-558f-bd9a-1aa8f8125b5d
-- title:
--   Transl Norm: in OK nat Mul
-- statement:
--   The Transl Norm construction uses the in OK nat Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TranslateCoprimeOrderNotIncreaseThetaCombNorm.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TranslateCoprimeOrderNotIncreaseThetaCombNorm.lean#L22-L24

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_f7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesTranslateNormLeStatement
import Definitions.hex_6b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPolesStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ScaledThetaTranslationQuotientEllipticStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesBoundedOneTorsionTranslateCmThetaStatement
import Definitions.hex_b1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateCoprimeOrderNotIncreaseThetaCombNorm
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TranslNorm

theorem GlobalTheory.MomOne.TranslNorm.inOK_natMul {d : ℕ} {z : ℂ} (n : ℕ) (h : InOK d z) : InOK d ((n : ℂ) * z) := by sorry
