-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_ptNorm_b9cb7cdc22d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:38.015551+00:00
-- url     : https://prove2.me/submissions/7c407b6c-73b7-4a0b-b264-f2378465fe7f

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Theorems.hex_ac.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_measurable_rho_2b0072a49548

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
theorem _root_.solution (m : ConeMetric ℂ J) (hm : IsSmoothMetric m) (n : ℕ) (g : MvPolynomial J ℤ) :
    Measurable (ptNorm m (Int.castRingHom ℂ) n g) := by
  unfold ptNorm
  exact ((MvPolynomial.continuous_eval _).measurable.norm).div ((measurable_rho m hm).pow_const n)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
