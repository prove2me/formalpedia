-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:48.30933+00:00
-- url     : https://prove2.me/submissions/c8f98a5a-eb4d-4fba-b7cd-50725860d6e4

import Mathlib
import Definitions.hex_61.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetAreaCompare
import Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_b9.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PProjectionFormula
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Theorems.hex_54.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LogIntegrable_equiv_521e79ad20a7
import Theorems.hex_e2.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PolySublevel_equiv_06dba7d7e2ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.SheetAreaCompare
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.SheetAreaCompare
theorem _root_.solution (d : ℕ) : ∃ c : NNReal, ∀ F : (Fin d → ℂ) → ℝ≥0∞,
    ∫⁻ y, F y = c * ∫⁻ y, F (WithLp.ofLp y)
      ∂(μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))) := by
  let e := (EuclideanSpace.equiv (Fin d) ℂ).toHomeomorph.toMeasurableEquiv
  let ν : Measure (Fin d → ℂ) := (μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e
  have : ν.IsAddHaarMeasure := (EuclideanSpace.equiv (Fin d) ℂ).isAddHaarMeasure_map _
  refine ⟨Measure.addHaarScalarFactor volume ν, fun F => ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul volume ν]
  rw [lintegral_smul_measure, lintegral_map_equiv F e]
  rfl
end GroundTheory.Heights₂.Heights.SheetAreaCompare
