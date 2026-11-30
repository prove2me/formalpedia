-- Prove2me | Theorems.hex_12.hex_92.Thm_GlobalTheory_HeckeInfTriv_continuous_infUnit
-- name    : GlobalTheory.HeckeInfTriv.continuous_infUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:20.244678+00:00
-- url     : https://prove2.me/theorems/12929cb5-0f79-5cb4-886d-75c4c739996e
-- title:
--   Hecke Inf Triv: continuous inf Unit
-- statement:
--   The Hecke Inf Triv construction uses the continuous inf Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOne.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOne.lean#L43-L47

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharConstOnTranslatesTrivialStatement
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsResidueClassNearRealEmbeddingsStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueDegreeOneOfLinearMemStatement
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticExistsIntegralGeneratorCommonDenominatoStatement
import Definitions.hex_4f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinitePlaceEqOfEmbeddingCompAlgebraMapEqStatement
import Definitions.hex_40.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImEmbeddingNeZeroOfNotMemRangeOfTotallyRealQuadrStatement
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit NumberField.mixedEmbedding
open GlobalTheory GlobalTheory.HeckeInfTriv
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]

theorem GlobalTheory.HeckeInfTriv.continuous_infUnit : Continuous (infUnit E) := by sorry
