-- Prove2me | Theorems.hex_06.hex_7a.Thm_GlobalTheory_CompanionTheory_AdeleTop_t2Space_finiteAdeleRing_of_numberField
-- name    : GlobalTheory.CompanionTheory.AdeleTop.t2Space_finiteAdeleRing_of_numberField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:36:01.186623+00:00
-- url     : https://prove2.me/theorems/067a1e3a-0d67-571d-9ccf-6adcbddfbd5e
-- title:
--   Adele Top: t2 Space finite Adele Ring of number Field
-- statement:
--   The Adele Top construction uses the t2 Space finite Adele Ring of number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelesLocallyCompactSecondCountable.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelesLocallyCompactSecondCountable.lean#L9-L12

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleTop

theorem GlobalTheory.CompanionTheory.AdeleTop.t2Space_finiteAdeleRing_of_numberField (F : Type) [Field F] [NumberField F] : T2Space (Af F) := by sorry
