-- Prove2me | Theorems.hex_15.hex_ae.Thm_GlobalTheory_KerStd_OneLetter_localLogarithm_eq_single_variable_oneLetter
-- name    : GlobalTheory.KerStd.OneLetter.localLogarithm_eq_single_variable_oneLetter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:12.734473+00:00
-- url     : https://prove2.me/theorems/15aea794-da19-5c21-a643-222870695472
-- title:
--   One Letter: local Logarithm eq single variable one Letter
-- statement:
--   The One Letter construction uses the local Logarithm eq single variable one Letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExponentShapeOfIntegralClassOneLetter.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExponentShapeOfIntegralClassOneLetter.lean#L21-L31

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_58.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrimeStatement
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_de.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExponentShapeOfIntegralClassOneLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.OneLetter
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq)
open Formalism.DworkPowerSeriesWeights (Integral mvExp)

theorem GlobalTheory.KerStd.OneLetter.localLogarithm_eq_single_variable_oneLetter (D : D7) (p : ℕ) [Fact p.Prime] (h1 : nP D p = 1) {β : Type} (v : OrbitPlaces.Pl D × β) :
    OrbitPlaces.logPl D p v = at1 v (lgF ℂ_[p] p) := by sorry
