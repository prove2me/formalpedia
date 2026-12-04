-- Prove2me | solution 1 for GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.conj_preimage_valBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:42.170215+00:00
-- url     : https://prove2.me/submissions/c9ff8641-db8d-4eb5-88dc-6a81c067bec6

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic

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
namespace GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
theorem _root_.solution (n : ℤ) :
    (conj K E) ⁻¹' (valBall E n : Set E) = (valBall E n : Set E) := by
  ext x
  exact conj_mem_valBall_iff
end GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
