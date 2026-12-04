-- Prove2me | Theorems.hex_23.hex_e7.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_map_conj_eq
-- name    : GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.map_conj_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:18.939485+00:00
-- url     : https://prove2.me/theorems/23e7de98-8cfb-5005-a0f3-5e4351397f7a
-- title:
--   Weil Rep: map conj eq
-- statement:
--   The Weil Rep construction uses the map conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L183-L190

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FiltrationCocycleLiftCriterion
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open ValuativeRel MeasureTheory Measure Topology Filter Polynomial
open scoped NNReal ENNReal
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  [hE : Fact (Module.finrank K E = 2)]

theorem GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.map_conj_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.map (conj K E) = μ := by sorry
