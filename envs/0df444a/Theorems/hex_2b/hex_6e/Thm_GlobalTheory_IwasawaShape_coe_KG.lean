-- Prove2me | Theorems.hex_2b.hex_6e.Thm_GlobalTheory_IwasawaShape_coe_KG
-- name    : GlobalTheory.IwasawaShape.coe_KG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:59.375958+00:00
-- url     : https://prove2.me/theorems/2b6e03e6-9030-572a-9f40-1068cee56aa7
-- title:
--   Iwasawa Shape: coe KG
-- statement:
--   The Iwasawa Shape construction uses the coe KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaIntegrationFormulaUpToConstant.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaIntegrationFormulaUpToConstant.lean#L51-L62

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_a6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLintegralEqOfMeasurable
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_94.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulusStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaUpToConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.IwasawaShape

theorem GlobalTheory.IwasawaShape.coe_KG {n : ℕ} (ε : Fin n → Bool) : (Formalism.REAL.KG ε : Set (Formalism.REAL.UJ ε)) = maxK ε := by sorry
