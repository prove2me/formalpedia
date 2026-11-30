-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:19:17.926847+00:00
-- url     : https://prove2.me/submissions/4cc7d69b-1dd8-4d20-bca7-a66d898a9442

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_01.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911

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
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (e : ℕ) : IsFiniteProjection (affChartIdeal e) (tailProj e) := by
  refine ⟨fun a b h => ?_, RingHom.Finite.of_surjective _ fun z => ⟨affChartEquiv e z, ?_⟩⟩
  · have := congrArg (affChartEquiv e) h
    rwa [affChartEquiv_projHom, affChartEquiv_projHom] at this
  · exact (affChartEquiv e).injective (affChartEquiv_projHom e _)
end GroundTheory.Heights₂.Heights
